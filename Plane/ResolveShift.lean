import Plane.ResolveTree
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Vertical derivatives along a shifted center

When multiplicity stays equal to m, the order-j vertical derivative
acquires the factor x^(m-j). This applies to each component separately.
-/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries BlowupJet Filter Topology

abbrev GermMap := Pt → Pt

def along (F : GermMap) (k : Fin 2) (j : ℕ) (ψ : ℝ → ℝ) (x : ℝ) :=
  iteratedDeriv j (fun y => F ![x,y] k) (ψ x)

def shift (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) := x*(φ x+c)

theorem shifted_deriv (f : ℝ → ℝ) (x c y : ℝ) (j : ℕ) :
    iteratedDeriv j (fun v => f (x*(v+c))) y = x^j * iteratedDeriv j f (x*(y+c)) := by
  rw [iteratedDeriv_comp_add_const j (fun t => f (x*t)) c]
  suffices ∀ t, iteratedDeriv j (fun v => f (x*v)) t = x^j * iteratedDeriv j f (x*t) from
    this (y+c)
  induction j with
  | zero => simp
  | succ j ih =>
    intro t
    rw [iteratedDeriv_succ,funext ih,deriv_const_mul_field,
      deriv_comp_mul_left,smul_eq_mul,iteratedDeriv_succ,pow_succ,mul_assoc]

theorem shift_analytic {φ : ℝ → ℝ} (h : AnalyticAt ℝ φ 0) (c : ℝ) :
    AnalyticAt ℝ (shift c φ) 0 := analyticAt_id.mul (h.add analyticAt_const)

theorem graph_near {φ : ℝ → ℝ} (h : AnalyticAt ℝ φ 0) (hz : φ 0 = 0) :
    Tendsto (fun x => (![x,φ x] : Pt)) (𝓝 0) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_id
  · have ht := h.continuousAt.tendsto
    rw [hz] at ht
    exact ht

theorem along_step {F G : GermMap} {m j : ℕ} {c : ℝ} {φ : ℝ → ℝ} {k : Fin 2}
    (hf : ∀ᶠ z in 𝓝 (0:Pt), F (chart false c z) = z 0 ^ m • G z)
    (hp : AnalyticAt ℝ φ 0) (hz : φ 0 = 0) (hj : j < m)
    (h₀ : iteratedDeriv j (fun y => F ![0,y] k) 0 = 0) :
    along F k j (shift c φ) =ᶠ[𝓝 0] fun x => x^(m-j) * along G k j φ x := by
  filter_upwards [(graph_near hp hz).eventually hf.eventually_nhds] with x hx
  by_cases hn : x = 0
  · subst x
    simp [along,shift,h₀,zero_pow (show m-j ≠ 0 by omega)]
  have ht : Tendsto (fun y => (![x,y] : Pt)) (𝓝 (φ x)) (𝓝 ![x,φ x]) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_id
  have he : (fun y => F ![x,x*(y+c)] k) =ᶠ[𝓝 (φ x)] fun y => x^m * G ![x,y] k :=
    (ht.eventually hx).mono fun y hy => congrFun hy k
  have h := he.iteratedDeriv_eq j
  rw [shifted_deriv (fun y => F ![x,y] k),iteratedDeriv_const_mul_field] at h
  apply mul_left_cancel₀ (pow_ne_zero j hn)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hj.le]
  exact h

end Plane.Resolve
