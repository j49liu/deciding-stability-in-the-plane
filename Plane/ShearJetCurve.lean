import Plane.ShearArcDefs
import Plane.BranchTestRE

/-!
# Finite Taylor tables for a shear

A table of the implicit function through order n+1 gives its derivative
through order n. Adding the slope of a ray changes only the linear
coefficient of the table.
-/
noncomputable section
namespace Plane.Foliate.ShearJet
open Euler.Net Filter Topology Polynomial AlgebraicSeries BlowupJet
open Resolve (Jet Expansion)
open Branch (jet jet_coeff)

def Implicit (d : ℕ) (ψ : ℝ → ℝ) :=
  AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ ∃ (J : Jet) (H : Pt → Pt),
    Coefficients Branch.graph d J ∧ Expansion J H ∧ J (0,1) 1 ≠ 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), H ![x,ψ x] 1 = 0

theorem implicit_of_chart {l a : ℕ} {Q : Chain.Poly} {v : ℕ → Pt → ℝ}
    {P : Pt → ℝ} {ψ : ℝ → ℝ} (h : Branch.Chart l Q a v P ψ) :
    Implicit (Branch.encode l Q [] a) ψ := by
  obtain ⟨J,he,hf,hn⟩ := h.data []
  exact ⟨h.curve,h.origin,J,_,he,hf,hn,h.solves⟩

def Fits (d n u : ℕ) :=
  ∃ T, Isolates.Valid Branch.graph d (n+n) T ∧ Curve.Powers u n ∧ Curve.entry u 1 0 = 0 ∧
    ∀ i < n+1, Curve.value (read T) 1 u 1 i = 0

def Adjust (u s n w : ℕ) :=
  Curve.Powers w n ∧ ∀ i < n+1,
    Curve.entry w 1 i = Curve.entry u 1 i + if i = 1 then (s:ℝ) else 0

def tilted (ψ : ℝ → ℝ) (s : ℕ) (t : ℝ) := t*(s:ℝ) + ψ t

variable {d n u w s : ℕ} {ψ : ℝ → ℝ} {A : Jet} {F : Pt → Pt}

theorem match_jet (hf : Expansion A F) (ha : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0)
    {q : Polynomial ℝ} (hq : q.coeff 0 = 0)
    (h : Sign.Vanish (n+1) (fun x => q.eval x - ψ x)) (k : Fin 2) {i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (jet (fun x => F ![x,ψ x] k)) = curveCoeff A 1 q k i := by
  have hd := h.graph hf 1 ha hz (Sign.poly_analytic q)
    (by simpa only [coeff_zero_eq_eval_zero] using hq) k i (Nat.lt_succ_of_le hi)
  rw [Sign.curve_deriv hf one_ne_zero hq] at hd
  simp only [Sign.arc,one_mul] at hd
  rw [jet_coeff,← hd,mul_div_cancel_left₀ _ (by positivity)]

theorem Implicit.fits (h : Implicit d ψ) (n : ℕ) : ∃ u, Fits d n u := by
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

theorem Fits.coeff (hu : Fits d n u) (h : Implicit d ψ) {i : ℕ} (hi : i ≤ n) :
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

theorem adjust_exists (u s n : ℕ) : ∃ w, Adjust u s n w := by
  let q : ℝ[X] := Curve.polynomial u n + C (s:ℝ) * X
  have he (i : ℕ) (hi : i ≤ n) :
      q.coeff i = Curve.entry u 1 i + if i = 1 then (s:ℝ) else 0 := by
    simp only [q,coeff_add,Curve.polynomial_coeff hi,coeff_C_mul,coeff_X]
    by_cases hi' : i = 1 <;> simp [hi',eq_comm]
  have ha (i : ℕ) (hi : i ≤ n) : IsAlgebraic ℚ (q.coeff i) := by
    rw [he i hi]
    exact ((Focal.Exact.algebraic_range _).mp ⟨_,rfl⟩).add
      (by split; exact isAlgebraic_natCast _; exact isAlgebraic_zero)
  obtain ⟨w,hw⟩ := Curve.matches_exists ha
  refine ⟨w,hw.powers,fun i hi => ?_⟩
  rw [hw 1 (by omega) i (by omega),pow_one,he i (by omega)]

theorem Implicit.tilt (h : Implicit d ψ) (s : ℕ) :
    AnalyticAt ℝ (tilted ψ s) 0 ∧ tilted ψ s 0 = 0 :=
  ⟨(analyticAt_id.mul analyticAt_const).add h.1,by simp [tilted,h.2.1]⟩

theorem Adjust.coeff (hw : Adjust u s n w) (hu : Fits d n u) (h : Implicit d ψ)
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

theorem Adjust.eval (hw : Adjust u s n w) (hu : Fits d n u) (h : Implicit d ψ)
    (hf : Expansion A F) (k : Fin 2) {i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (jet (fun x => F ![x,tilted ψ s x] k)) =
      Curve.value A 1 w k i := by
  let q := Curve.polynomial w n
  obtain ⟨ha,hz⟩ := h.tilt s
  have hh (j : ℕ) (hj : j ≤ n) :
      PowerSeries.coeff j (jet (tilted ψ s)) = q.coeff j :=
    (hw.coeff hu h hj).trans (Curve.polynomial_coeff hj).symm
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

end Plane.Foliate.ShearJet
