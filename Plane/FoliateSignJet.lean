import Plane.FoliateCode
import Plane.ResolveCenterFactor
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # The finite Taylor coefficient after polynomial substitution -/
noncomputable section
namespace Plane.Foliate.Sign
open Euler.Net AlgebraicSeries BlowupJet Finset Polynomial Filter Topology
open Resolve (Jet Expansion)

variable {f g : ℝ → ℝ} {s : ℝ} {A : Jet} {F : Pt → Pt} {q : Polynomial ℝ} {n : ℕ}

def Vanish (n : ℕ) (f : ℝ → ℝ) :=
  ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), f x = x^n * g x

theorem vanish_iff (hf : AnalyticAt ℝ f 0) :
    Vanish n f ↔ ∀ i < n, iteratedDeriv i f 0 = 0 := by
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf,natCast_le_analyticOrderAt hf]
  simp [Vanish]

theorem Vanish.derivs (h : Vanish n (fun x => f x - g x)) (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (i : ℕ) (hi : i < n) :
    iteratedDeriv i f 0 = iteratedDeriv i g 0 := by
  have he := (vanish_iff (hf.fun_sub hg)).mp h i hi
  rwa [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,sub_eq_zero] at he

theorem poly_analytic (q : Polynomial ℝ) : AnalyticAt ℝ q.eval 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.fun_add hq).congr (Eventually.of_forall fun x => (eval_add ..).symm)
  | monomial i c =>
    have he : (monomial i c).eval = fun x : ℝ => c * x^i := funext fun _ => eval_monomial ..
    rw [he]
    exact analyticAt_const.mul (analyticAt_id.pow _)

theorem poly_deriv (q : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n q.eval 0 = (n.factorial:ℝ) * q.coeff n := by
  have hd : iteratedDeriv n q.eval = (derivative^[n] q).eval := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
      exact funext fun x => Polynomial.deriv _
  simp only [hd,← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,
    nsmul_eq_mul]

def arc (s : ℝ) (f : ℝ → ℝ) (x : ℝ) : Pt := ![s*x,f x]

theorem arc_analytic (s : ℝ) (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (arc s f) 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_const.mul analyticAt_id
  · exact hf

theorem arc_zero (s : ℝ) (hz : f 0 = 0) : arc s f 0 = 0 := by
  funext i
  fin_cases i <;> simp [arc,hz]

theorem along (hf : Expansion A F) (s : ℝ) (hg : AnalyticAt ℝ g 0)
    (hz : g 0 = 0) (k : Fin 2) : AnalyticAt ℝ (fun x => F (arc s g x) k) 0 :=
  ((proj k).analyticAt _).comp (hf.analytic.comp_of_eq (arc_analytic s hg) (arc_zero s hz))

private def box (n : ℕ) := (range n) ×ˢ (range n)
private def trunc (A : Jet) (n : ℕ) (z : Pt) := ∑ p ∈ box n, term A z p

private theorem tail (hf : Expansion A F) (n : ℕ) :
    ∃ B : Jet, AtLeast n B ∧ Expansion B (fun z => F z - trunc A n z) := by
  let C : Jet := fun p => if p ∈ box n then A p else 0
  refine ⟨fun p => A p - C p,?_,?_⟩
  · rintro ⟨i,j⟩ hij
    change i+j < n at hij
    simp [C,box,show i < n by omega,show j < n by omega]
  filter_upwards [hf] with z hz
  have htr : HasSum (term C z) (trunc A n z) := by
    have hh : trunc A n z = ∑ p ∈ box n, term C z p :=
      sum_congr rfl fun _ hp => by simp [term,C,hp]
    rw [hh]
    exact hasSum_sum_of_ne_finset_zero fun p hp => by simp [term,C,hp]
  exact (hz.sub htr).congr_fun fun p => by simp [term,smul_sub]

private theorem trunc_eval (A : Jet) (s : ℝ) (q : Polynomial ℝ) (k : Fin 2) (n : ℕ) (x : ℝ) :
    trunc A (n+1) (arc s q.eval x) k = (curvePoly A s q k n).eval x := by
  simp only [trunc,box,Finset.sum_product,Finset.sum_apply,curvePoly,eval_finsetSum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [term,arc,mul_pow]
  ring

/-- After removing a square of coefficients, the remaining terms
have total degree at least n+1. A centered chart factors out the
corresponding power of the curve parameter. -/
theorem curve_deriv (hf : Expansion A F) (hs : s ≠ 0) (hq : q.coeff 0 = 0)
    (k : Fin 2) (n : ℕ) :
    iteratedDeriv n (fun x => F (arc s q.eval x) k) 0 =
      (n.factorial:ℝ) * curveCoeff A s q k n := by
  obtain ⟨r,hr⟩ := X_dvd_iff.mpr hq
  let c := r.eval 0 / s
  let v (x : ℝ) := r.eval x / s - c
  have hv : AnalyticAt ℝ v 0 := (poly_analytic r).div_const.sub analyticAt_const
  have hz : v 0 = 0 := sub_self _
  have he (x : ℝ) : chart false c (arc s v x) = arc s q.eval x := by
    funext i
    fin_cases i
    · rfl
    · simp [chart,arc,v,hr]
      field_simp
  obtain ⟨B,hB,htr⟩ := tail hf (n+1)
  obtain ⟨G,hG,ht⟩ := divide_near (pull_near false c htr) hB.pull_divisible
  have hg : Expansion (divide (n+1) (pull false c B)) G := hG
  have hp : Tendsto (arc s v) (𝓝 0) (𝓝 0) := by
    simpa only [arc_zero s hz] using (arc_analytic s hv).continuousAt.tendsto
  have h : Vanish (n+1) (fun x =>
      F (arc s q.eval x) k - (curvePoly A s q k n).eval x) := by
    refine ⟨fun x => s^(n+1) * G (arc s v x) k,analyticAt_const.mul (along hg s hv hz k),?_⟩
    filter_upwards [hp.eventually ht] with x hx
    rw [he] at hx
    rw [← trunc_eval]
    have hy := congrFun hx k
    change F (arc s q.eval x) k - trunc A (n+1) (arc s q.eval x) k =
      (s*x)^(n+1) * G (arc s v x) k at hy
    rw [hy,mul_pow]
    ring
  rw [h.derivs (along hf s (poly_analytic q) (by simpa only [coeff_zero_eq_eval_zero] using hq) k)
    (poly_analytic _) n (Nat.lt_succ_self _),poly_deriv]
  rfl

end Plane.Foliate.Sign
