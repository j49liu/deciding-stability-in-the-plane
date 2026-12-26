import Plane.Zoom

/-! # Uniform polynomial bounds after spatial dilation

Extend the natural parameter of each sine formula to a real coordinate.
The resulting field has temperate growth on the product space. On every
integer slice its Jacobian at the origin is the same. The mean value
theorem then cancels the parameter dependence by shrinking the slice.
-/
noncomputable section
namespace Plane.Escape.Zoom
open Function Metric
open scoped ContDiff

private theorem extend_formula {f : ℕ → Pt → ℝ} (h : Sine f) :
    ∃ g : ℝ × ℂ → ℝ, HasTemperateGrowth g ∧
      ∀ (e : ℕ) (z : ℂ), g (e,z) = f e (coords z) := by
  induction h with
  | const a => exact ⟨_,.const (a:ℝ),fun _ _ => rfl⟩
  | param => exact ⟨_,(ContinuousLinearMap.fst ℝ ℝ ℂ).hasTemperateGrowth,fun _ _ => rfl⟩
  | coord i =>
    exact ⟨_,(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).hasTemperateGrowth.comp
      (coords.hasTemperateGrowth.comp (ContinuousLinearMap.snd ℝ ℝ ℂ).hasTemperateGrowth),
      fun _ _ => rfl⟩
  | add _ _ hf hg =>
    obtain ⟨f,hf,he⟩ := hf
    obtain ⟨g,hg,hg'⟩ := hg
    exact ⟨_,hf.add hg,fun i z => congrArg₂ (· + ·) (he i z) (hg' i z)⟩
  | mul _ _ hf hg =>
    obtain ⟨f,hf,he⟩ := hf
    obtain ⟨g,hg,hg'⟩ := hg
    exact ⟨_,hf.mul hg,fun i z => congrArg₂ (· * ·) (he i z) (hg' i z)⟩
  | sin _ _ hf =>
    obtain ⟨f,hf,he⟩ := hf
    exact ⟨_,Real.hasTemperateGrowth_sin.comp hf,fun e z => congrArg Real.sin (he e z)⟩

variable {H : Formula} {M : ℕ}

def original (H : Formula) (M e : ℕ) (z : ℂ) : ℂ := coords.symm (field M H e (coords z))

theorem extend_original (h : EscapeFamily H M) :
    ∃ g : ℝ × ℂ → ℂ, HasTemperateGrowth g ∧
      ∀ (e : ℕ) (z : ℂ), g (e,z) = original H M e z := by
  obtain ⟨f,hf,he⟩ := extend_formula (h.formula 0)
  obtain ⟨g,hg,hg'⟩ := extend_formula (h.formula 1)
  let v (i : Fin 2) := coords.symm (Pi.single i 1)
  refine ⟨_,(hf.smul (.const (v 0))).add (hg.smul (.const (v 1))),fun e z => ?_⟩
  apply coords.injective
  change coords (f (e,z) • v 0 + g (e,z) • v 1) = _
  simp only [original,v,he,hg',map_add,map_smul,coords.apply_symm_apply]
  funext i
  fin_cases i <;> simp

private theorem slice_bound {g : ℝ × ℂ → ℂ} (h : ContDiff ℝ ∞ g)
    (n : ℕ) (t : ℝ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n (fun w : ℂ => g (t,w)) z‖ ≤
      ‖iteratedFDeriv ℝ n g (t,z)‖ := by
  let J := ContinuousLinearMap.inr ℝ ℝ ℂ
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun w => by simp [J,Prod.norm_def]
  have hs : ContDiff ℝ ∞ (fun x : ℝ × ℂ => g ((t,0) + x)) :=
    h.comp (contDiff_const.add contDiff_id)
  have he : (fun w : ℂ => g (t,w)) = (fun x : ℝ × ℂ => g ((t,0) + x)) ∘ J := by
    funext w
    simp [J]
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [he,J.iteratedFDeriv_comp_right hs z hn,iteratedFDeriv_comp_add_left]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJ)).trans ?_
  simp [J]

theorem original_bound (h : EscapeFamily H M) (n : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (e : ℕ) (z : ℂ),
      ‖iteratedFDeriv ℝ n (original H M e) z‖ ≤ C * size d e * (1+‖z‖)^d := by
  obtain ⟨g,hg,he⟩ := extend_original h
  obtain ⟨d,C,hC,hb⟩ := hg.norm_iteratedFDeriv_le_uniform n
  refine ⟨d,C,hC,fun e z => ?_⟩
  rw [← show (fun w : ℂ => g (e,w)) = original H M e from funext (he e)]
  refine (slice_bound hg.1 n e z).trans ((hb n le_rfl (e,z)).trans ?_)
  rw [size,mul_assoc,← mul_pow,Prod.norm_def,Real.norm_natCast]
  have hn : 0 ≤ (e:ℝ)*‖z‖ := by positivity
  apply mul_le_mul_of_nonneg_left _ hC
  apply pow_le_pow_left₀ (by positivity)
  rcases le_total (e:ℝ) ‖z‖ with he'|he'
  · rw [max_eq_right he']
    nlinarith [Nat.cast_nonneg (α := ℝ) e]
  rw [max_eq_left he']
  nlinarith [norm_nonneg z]

theorem original_jacobian (h : EscapeFamily H M) (e : ℕ) :
    fderiv ℝ (original H M e) 0 = (-10 : ℝ) • ContinuousLinearMap.id ℝ ℂ := by
  have hd : HasFDerivAt (field M H e) ((-10 : ℝ) • ContinuousLinearMap.id ℝ Pt) (coords 0) :=
    by rw [map_zero]; exact h.derivative e
  have hc := coords.symm.toContinuousLinearMap.hasFDerivAt.comp 0
    (hd.comp 0 coords.toContinuousLinearMap.hasFDerivAt)
  apply HasFDerivAt.fderiv
  convert! hc using 1
  ext u
  simp

theorem raw_derivative (h : EscapeFamily H M) (d e : ℕ) (z : ℂ) :
    fderiv ℝ (raw H M d e) z =
      fderiv ℝ (original H M e) ((size d e)⁻¹ • z) := by
  have hf : Differentiable ℝ (original H M e) :=
    (field_temperate h coords e).1.differentiable (by simp)
  have hi := (hasFDerivAt_id (𝕜 := ℝ) z).fun_const_smul (size d e)⁻¹
  have hh := (((hf _).hasFDerivAt.comp z hi).fun_const_smul (size d e))
  have he : raw H M d e = fun w => size d e • original H M e ((size d e)⁻¹ • w) := by
    funext w
    simp only [raw,symm_apply,chart_apply,original,map_smul]
  rw [he]
  apply HasFDerivAt.fderiv
  convert! hh using 1
  ext u
  simp [smul_inv_smul₀ (size_pos d e).ne']

theorem raw_bound (h : EscapeFamily H M) :
    ∃ (d k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (e : ℕ) (z : ℂ),
      ‖fderiv ℝ (raw H M d e) z‖ ≤ C * (1+‖z‖)^k := by
  obtain ⟨d,C,hC,hb⟩ := original_bound h 2
  refine ⟨d,d+1,C+10,by positivity,fun e z => ?_⟩
  let w := (size d e)⁻¹ • z
  have hs := size_pos d e
  have hw : ‖w‖ = (size d e)⁻¹ * ‖z‖ := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hwz : ‖w‖ ≤ ‖z‖ := by
    rw [hw]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_size d e))
  let G := fderiv ℝ (original H M e)
  have hg : Differentiable ℝ G :=
    (contDiff_infty_iff_fderiv.mp (field_temperate h coords e).1).2.differentiable (by simp)
  have hb' (x : ℂ) (hx : x ∈ closedBall 0 ‖z‖) :
      ‖fderiv ℝ G x‖ ≤ C * size d e * (1+‖z‖)^d := by
    have hx' : ‖x‖ ≤ ‖z‖ := by simpa using hx
    rw [← norm_iteratedFDeriv_one,show G = fderiv ℝ (original H M e) from rfl,
      norm_iteratedFDeriv_fderiv]
    exact (hb e x).trans (by gcongr)
  have hm := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hg y) hb' (x := 0) (by simp) (y := w) (by simpa using hwz)
  have h₀ : ‖G 0‖ = 10 := by
    unfold G
    rw [original_jacobian h,norm_smul,ContinuousLinearMap.norm_id]
    norm_num
  rw [raw_derivative h]
  refine (norm_le_norm_sub_add (G w) (G 0)).trans ((add_le_add hm h₀.le).trans ?_)
  rw [sub_zero,hw]
  calc
    _ = C * (1+‖z‖)^d * ‖z‖ + 10 := by field_simp
    _ ≤ C * (1+‖z‖)^(d+1) + 10 * (1+‖z‖)^(d+1) := by
      apply add_le_add
      · rw [pow_succ,← mul_assoc]
        gcongr
        simp
      exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by simp))
    _ = _ := by ring

end Plane.Escape.Zoom
