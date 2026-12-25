import Plane.RotationSection

/-! # Constructing the complex representative of a real analytic planar germ

Expand every real multilinear coefficient in the two coordinate
directions. The complexified coefficient of order n has norm at most
2^n times the original norm, which preserves a positive radius of
convergence.
-/

noncomputable section
namespace Plane.Return.Rotation
open Filter Set Topology
open scoped NNReal

namespace Complexification
open ContinuousMultilinearMap

def coord : ℂ →L[ℝ] XY :=
  (Complex.ofRealCLM.comp Complex.reCLM).prod (Complex.ofRealCLM.comp Complex.imCLM)

def dir (b : Bool) : ℂ := if b then Complex.I else 1
def part (b : Bool) (x : ℂ) := if b then x.im else x.re
def proj (b : Bool) : XY →L[ℂ] ℂ :=
  if b then ContinuousLinearMap.snd ℂ ℂ ℂ else ContinuousLinearMap.fst ℂ ℂ ℂ

lemma parts (x : ℂ) : ∑ b : Bool, part b x • dir b = x := by
  simp [dir,part,Complex.real_smul,add_comm,Complex.re_add_im]

lemma proj_coord (x : ℂ) (b : Bool) : proj b (coord x) = ↑(part b x) := by
  cases b <;> rfl

lemma norm_coord (x : ℂ) : ‖coord x‖ ≤ ‖x‖ := by
  change ‖((x.re:ℂ),(x.im:ℂ))‖ ≤ ‖x‖
  simpa [Prod.norm_def] using And.intro (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x)

variable (p : FormalMultilinearSeries ℝ ℂ ℂ)

def lift : FormalMultilinearSeries ℂ XY XY := fun n =>
  ∑ e : Fin n → Bool, (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (coord (p n (fun j => dir (e j))))).compContinuousLinearMap
    (fun j => proj (e j))

lemma diagonal (n : ℕ) (x : ℂ) :
    lift p n (fun _ => coord x) = coord (p n (fun _ => x)) := by
  have he := (p n).map_sum (α := fun _ => Bool) (fun _ b => part b x • dir b)
  simp only [parts] at he
  rw [he,_root_.map_sum,lift,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [compContinuousLinearMap_apply,mkPiRing_apply,
    (p n).map_smul_univ (fun j => part (e j) x) (fun j => dir (e j)),_root_.map_smul]
  simp only [proj_coord,← Complex.ofReal_prod,Complex.coe_smul]

lemma bound (n : ℕ) : ‖lift p n‖ ≤ 2^n * ‖p n‖ := by
  unfold lift
  apply (norm_sum_le _ _).trans
  have hp (b : Bool) : ‖proj b‖ ≤ 1 := by
    cases b
    · exact ContinuousLinearMap.norm_fst_le ..
    · exact ContinuousLinearMap.norm_snd_le ..
  have hd (b : Bool) : ‖dir b‖ = 1 := by cases b <;> simp [dir]
  apply le_trans (b := ∑ _ : Fin n → Bool, ‖p n‖)
  · apply Finset.sum_le_sum
    intro e _
    refine (norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_mkPiRing]
    have hprod : ∏ j, ‖proj (e j)‖ ≤ 1 := by
      simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
        (fun j _ => norm_nonneg (proj (e j))) (fun j _ => hp (e j)))
    exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans
      ((norm_coord _).trans (by simpa [hd] using (p n).le_opNorm (fun j => dir (e j))))
  · simp

lemma positive (h : 0 < p.radius) : 0 < (lift p).radius := by
  obtain ⟨C,R,hC,hR,hp⟩ := p.le_mul_pow_of_radius_pos h
  let r : ℝ≥0 := ⟨(2*R)⁻¹, by positivity⟩
  have hr : 0 < r := by change (0:ℝ) < (2*R)⁻¹; positivity
  refine (ENNReal.coe_pos.mpr hr).trans_le ((lift p).le_radius_of_bound C fun n => ?_)
  calc
    ‖lift p n‖ * r.val^n ≤ (2^n * (C * R^n)) * r.val^n :=
      mul_le_mul_of_nonneg_right ((bound p n).trans
        (mul_le_mul_of_nonneg_left (hp n) (by positivity))) (by positivity)
    _ = C := by
      change (2^n * (C * R^n)) * ((2*R)⁻¹)^n = C
      rw [inv_pow,mul_pow]
      field_simp

theorem representation {F : ℂ → ℂ} (ha : AnalyticAt ℝ F 0) :
    ∃ g : XY → XY, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), g (coord z) = coord (F z) := by
  obtain ⟨p,hp⟩ := ha
  have hq := (lift p).hasFPowerSeriesOnBall (positive p hp.radius_pos)
  have ht : Tendsto coord (𝓝 0) (𝓝 0) := by simpa using coord.continuous.tendsto 0
  refine ⟨_,hq.analyticAt,?_⟩
  filter_upwards [ht.eventually hq.hasFPowerSeriesAt.eventually_hasSum,hp.eventually_hasSum]
    with z hz hF
  simp only [zero_add,diagonal] at hz hF
  exact hz.unique (coord.hasSum hF)

end Complexification

variable {F : ℂ → ℂ}

theorem Field.of_germ (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (hd : HasFDerivAt F (Complex.I • ContinuousLinearMap.id ℝ ℂ) 0)
    (ha : AnalyticAt ℝ F 0) : Field F :=
  ⟨hl,hz,hd,Complexification.representation ha⟩

theorem Field.of_analytic (ha : ∀ z, AnalyticAt ℝ F z) (hz : F 0 = 0)
    (hd : HasFDerivAt F (Complex.I • ContinuousLinearMap.id ℝ ℂ) 0) : Field F := by
  have hc : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun z => (ha z).contDiffAt
  exact of_germ hc.locallyLipschitz hz hd (ha 0)

end Plane.Return.Rotation
