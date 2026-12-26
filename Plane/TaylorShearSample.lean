import Plane.ShearJet

/-!
# Sampling a shear with a general Taylor oracle

The field and the implicit equation can have different coefficient
graphs. The finite tables for the implicit equation use only the graph
of that equation. The adjusted ray and interpolation use the same
formulas as for a marked Noetherian branch.
-/

noncomputable section
namespace Plane.Foliate.TaylorShear
open Euler.Net Filter Topology Polynomial AlgebraicSeries BlowupJet Finset
open Resolve (Jet Expansion)
open Branch (jet jet_coeff)
open ShearJet (Adjust tilted match_jet adjust_exists sample rowSum)

def Implicit (g : Isolates.Graph) (d : ℕ) (ψ : ℝ → ℝ) :=
  AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ ∃ (J : Jet) (H : Pt → Pt),
    Coefficients g d J ∧ Expansion J H ∧ J (0,1) 1 ≠ 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), H ![x,ψ x] 1 = 0

def Fits (g : Isolates.Graph) (d n u : ℕ) :=
  ∃ T, Isolates.Valid g d (n+n) T ∧ Curve.Powers u n ∧ Curve.entry u 1 0 = 0 ∧
    ∀ i < n+1, Curve.value (read T) 1 u 1 i = 0

variable {g : Isolates.Graph} {d n u w s : ℕ} {ψ : ℝ → ℝ} {A : Jet} {F : Pt → Pt}

theorem Implicit.fits (h : Implicit g d ψ) (n : ℕ) : ∃ u, Fits g d n u := by
  obtain ⟨ha,hz,J,H,hJ,hH,hn,he⟩ := h
  obtain ⟨q,hq,h⟩ := Sign.approx ha hz n
  have he' : jet (fun x => H ![x,ψ x] 1) = 0 := by
    apply (Branch.jet_zero _).mpr he
    simpa only [Sign.arc,one_mul] using Sign.along hH 1 ha hz 1
  have hy (i : ℕ) (hi : i ≤ n) : curveCoeff J 1 q 1 i = 0 := by
    rw [← match_jet hH ha hz hq h 1 hi,he',map_zero]
  obtain ⟨u,hu⟩ := Curve.matches_exists (Curve.forced hJ hn isAlgebraic_one hq hy)
  obtain ⟨T,hT⟩ := table_exists hJ (n+n)
  refine ⟨u,T,hT,hu.powers,hu.zero.trans hq,?_⟩
  intro i hi
  have hi' := Nat.le_of_lt_succ hi
  rw [Curve.value_read hJ hT 1 hi',hu.value J 1 1 hi',hy i hi']

theorem Fits.coeff (hu : Fits g d n u) (h : Implicit g d ψ) {i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (jet ψ) = Curve.entry u 1 i := by
  obtain ⟨ha,hz,J,H,hJ,hH,hn,he⟩ := h
  obtain ⟨T,hT,hp,h₀,hy⟩ := hu
  let q := Curve.polynomial u n
  have hq : q.coeff 0 = 0 := hp.matches.zero.symm.trans h₀
  have hq0 : q.eval 0 = 0 := by rwa [← coeff_zero_eq_eval_zero]
  have hd : Sign.Vanish (n+1) (fun x => H (Sign.arc 1 q.eval x) 1) := by
    apply (Sign.vanish_iff (Sign.along hH 1 (Sign.poly_analytic q) hq0 1)).mpr
    intro j hj
    have hj' := Nat.le_of_lt_succ hj
    rw [Sign.curve_deriv hH one_ne_zero hq,← hp.matches.value J 1 1 hj',
      ← Curve.value_read hJ hT 1 hj',hy j hj,mul_zero]
  have he' : ∀ᶠ x in 𝓝 (0:ℝ), H (Sign.arc 1 ψ x) 1 = 0 := by
    simpa only [Sign.arc,one_mul] using he
  have hv := hd.back hH ha hz (Sign.poly_analytic q) hq0 he' hn
  rw [jet_coeff,← hv.derivs (Sign.poly_analytic q) ha i (by omega),Sign.poly_deriv,
    mul_div_cancel_left₀ _ (by positivity)]
  exact Curve.polynomial_coeff hi

theorem Implicit.tilt (h : Implicit g d ψ) (s : ℕ) :
    AnalyticAt ℝ (tilted ψ s) 0 ∧ tilted ψ s 0 = 0 :=
  ⟨(analyticAt_id.mul analyticAt_const).add h.1,by simp [tilted,h.2.1]⟩

theorem tilted_coeff (hw : Adjust u s n w) (hu : Fits g d n u) (h : Implicit g d ψ)
    {i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (jet (tilted ψ s)) = Curve.entry w 1 i := by
  rw [show tilted ψ s = (fun x : ℝ => x * (s:ℝ) + ψ x) from rfl,
    Branch.jet_add (f := fun x : ℝ => x * (s:ℝ)) (analyticAt_id.mul analyticAt_const) h.1,map_add,
    hu.coeff h hi,hw.2 i (by omega),add_comm]
  congr 1
  rw [jet_coeff,iteratedDeriv_mul_const_field,iteratedDeriv_fun_id]
  split <;> rename_i hi'
  · simp [hi']
  by_cases hi'' : i = 1 <;> simp [hi'']

theorem tilted_eval (hw : Adjust u s n w) (hu : Fits g d n u) (h : Implicit g d ψ)
    (hf : Expansion A F) (k : Fin 2) {i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (jet (fun x => F ![x,tilted ψ s x] k)) =
      Curve.value A 1 w k i := by
  let q := Curve.polynomial w n
  obtain ⟨ha,hz⟩ := h.tilt s
  have hh (j : ℕ) (hj : j ≤ n) :
      PowerSeries.coeff j (jet (tilted ψ s)) = q.coeff j :=
    (tilted_coeff hw hu h hj).trans (Curve.polynomial_coeff hj).symm
  have hq : q.coeff 0 = 0 := by rw [← hh 0 (Nat.zero_le _),PowerSeries.coeff_zero_eq_constantCoeff,
    Branch.jet_const,hz]
  have hv : Sign.Vanish (n+1) (fun x => q.eval x - tilted ψ s x) := by
    apply (Sign.vanish_iff ((Sign.poly_analytic q).fun_sub ha)).mpr
    intro j hj
    have hj' := hh j (Nat.le_of_lt_succ hj)
    rw [jet_coeff,div_eq_iff (by positivity)] at hj'
    rw [iteratedDeriv_fun_sub (Sign.poly_analytic q).contDiffAt ha.contDiffAt,
      Sign.poly_deriv,hj',mul_comm,sub_self]
  rw [match_jet hf ha hz hq hv k hi,hw.1.matches.value A 1 k hi]

def Data (g : Isolates.Graph) (e d n s T u w : ℕ) :=
  Isolates.Valid machine e ((n+1)+(n+1)) T ∧ Fits g d (n+1) u ∧ Adjust u s (n+1) w

variable {e T : ℕ} {B : Jet}

theorem data_exists (he : Coefficients machine e A) (h : Implicit g d ψ) (n s : ℕ) :
    ∃ T u w, Data g e d n s T u w := by
  obtain ⟨T,hT⟩ := table_exists he ((n+1)+(n+1))
  obtain ⟨u,hu⟩ := h.fits (n+1)
  obtain ⟨w,hw⟩ := adjust_exists u s (n+1)
  exact ⟨T,u,w,hT,hu,hw⟩

theorem Data.eval (ht : Data g e d n s T u w) (he : Coefficients machine e A)
    (hf : Expansion A F) (h : Implicit g d ψ) (k : Fin 2) {i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (jet (fun x => F ![x,tilted ψ s x] k)) =
      Curve.value (read T) 1 w k i := by
  have hi' := hi.trans (Nat.le_succ n)
  rw [Curve.value_read he ht.1 k hi',tilted_eval ht.2.2 ht.2.1 h hf k hi']

theorem Data.derivative_coeff (ht : Data g e d n s T u w) (h : Implicit g d ψ) {i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (jet (deriv ψ)) =
      Curve.entry u 1 (i+1) * ((i+1:ℕ):ℝ) := by
  rw [Branch.jet_deriv h.1,PowerSeries.coeff_derivative,
    ht.2.1.coeff h (Nat.succ_le_succ hi),Nat.cast_add,Nat.cast_one]

theorem Data.correct (ht : Data g e d n s T u w) (he : Coefficients machine e A)
    (hf : Expansion A F) (h : Implicit g d ψ) (hb : Expansion B (sheared F ψ)) (k : Fin 2) :
    sample T u w n k = rowSum B n s k := by
  have hr : PowerSeries.coeff n (jet (fun t => sheared F ψ (Chain.ray s t) k)) =
      rowSum B n s k := by
    rw [jet_coeff,Chain.ray_deriv hb,mul_div_cancel_left₀ _ (by positivity)]
    rfl
  rw [← hr]
  fin_cases k
  · exact (ht.eval he hf h 0 le_rfl).symm
  let V := fun k : Fin 2 => fun x => F ![x,tilted ψ s x] k
  have ha (k : Fin 2) : AnalyticAt ℝ (V k) 0 := by
    simpa only [V,Sign.arc,one_mul] using
      Sign.along hf 1 (h.tilt s).1 (h.tilt s).2 k
  change Curve.value (read T) 1 w 1 n - _ =
    PowerSeries.coeff n (jet (fun t => V 1 t - deriv ψ t * V 0 t))
  rw [Branch.jet_sub (ha 1) (h.1.deriv.fun_mul (ha 0)),map_sub,
    Branch.jet_mul h.1.deriv (ha 0),PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (jet (deriv ψ)) * PowerSeries.coeff j (jet (V 0)))]
  refine congrArg₂ (· - ·) (ht.eval he hf h 1 le_rfl).symm (sum_congr rfl ?_)
  intro i hi
  exact congrArg₂ (· * ·) (ht.derivative_coeff h (Nat.le_of_lt_succ (mem_range.mp hi))).symm
    (ht.eval he hf h 0 (Nat.sub_le n i)).symm

end Plane.Foliate.TaylorShear
