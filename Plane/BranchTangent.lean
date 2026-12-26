import Plane.BranchCode
import Plane.BranchRestrict

/-!
# Tangential differentiation along the implicit graph

The chain supplies derivatives in directions (1,0) and (1,1).
Their difference is the vertical derivative. The determinant of the
two directional gradients therefore gives the tangential derivative
without division by a possibly vanishing factor.
-/
noncomputable section
namespace Plane.Branch
open Chain Euler.Net Filter Topology
open Focal.Exact (algebraicNames)

private def minusOne : ℕ := (algebraicNames.rat (-1)).choose

private def negUnit (e : ℕ) : Poly := [[minusOne + (get e).1.length]]

def tangent (e : ℕ) (A B : Poly) : Poly :=
  times (diff (along e 1) A) (diff (along e 0) B) ++
    times (negUnit e) (times (diff (along e 0) A) (diff (along e 1) B))

theorem tangent_pr {α : Type} [Primcodable α] {e : α → ℕ} {A : α → Poly}
    (he : Primrec e) (ha : Primrec A) : Primrec₂ (fun x => tangent (e x) (A x)) := by
  have hl := Primrec.list_length.comp (Primrec.fst.comp (get_pr.comp he))
  have hu : Primrec (fun x => negUnit (e x)) :=
    Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.nat_add.comp (.const minusOne) hl) (.const []))
      (.const [])
  have hd (i : ℕ) := diff_pr (he.comp (Primrec.fst (α := α) (β := Poly))) (.const i) .snd
  exact (Primrec.list_append.comp
    (times_pr.comp ((diff_pr he (.const 1) ha).comp .fst) (hd 0))
    (times_pr.comp (hu.comp .fst)
      (times_pr.comp ((diff_pr he (.const 0) ha).comp .fst) (hd 1)))).to₂

variable {e a : ℕ} {A : Poly} {v : ℕ → Pt → ℝ} {P : Pt → ℝ} {ψ : ℝ → ℝ}

private theorem negUnit_eval (h : Chain.System e v) :
    ∀ᶠ z in 𝓝 (0:Pt), Chain.eval v (negUnit e) z = -1 := by
  have hc : Isolates.Level.read minusOne = -1 := by
    simpa [minusOne,Isolates.Level.read] using (algebraicNames.rat (-1)).choose_spec
  filter_upwards [h.env_value (negUnit e)] with z hz
  have hi : ¬ minusOne + (get e).1.length < (get e).1.length :=
    not_lt.mpr (Nat.le_add_left _ _)
  rw [← hz]
  simp [negUnit,value,word,env,hi,initial,row,hc]

theorem graph_analytic (h : Chart e A a v P ψ) :
    AnalyticAt ℝ (path ψ) 0 := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact analyticAt_id
  · exact h.curve

theorem graph_origin (h : Chart e A a v P ψ) : path ψ 0 = 0 := by
  ext i
  fin_cases i <;> simp [path,h.origin]

theorem graph_tends (h : Chart e A a v P ψ) : Tendsto (path ψ) (𝓝 0) (𝓝 0) := by
  simpa only [graph_origin h] using (graph_analytic h).continuousAt.tendsto

private theorem graph_diff {x : ℝ} (hx : DifferentiableAt ℝ ψ x) :
    HasDerivAt (path ψ) (ray 0 1 + deriv ψ x • (ray 1 1 - ray 0 1)) x := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [ray,path]
  · exact hasDerivAt_id' x
  · exact hx

theorem direction_eval (h : Chain.System e v) (B : Poly) (s : ℕ) :
    ∀ᶠ z in 𝓝 (0:Pt), fderiv ℝ (Chain.eval v B) z (ray s 1) =
      Chain.eval v (diff (along e s) B) z := by
  have hB : AnalyticAt ℝ (Chain.eval v B) 0 := h.poly B
  filter_upwards [hB.eventually_analyticAt,h.direction B s] with z hz he
  have hh : HasFDerivAt (Chain.eval v B) (fderiv ℝ (Chain.eval v B) z) (z + ray s 0) := by
    rw [ray_zero,add_zero]
    exact hz.differentiableAt.hasFDerivAt
  have hd := hh.comp_hasDerivAt 0 (shifted z s)
  exact hd.unique he

private theorem graph_rule (h : Chart e A a v P ψ) (B : Poly) :
    ∀ᶠ x in 𝓝 (0:ℝ), deriv (restrict v ψ B) x =
      restrict v ψ (diff (along e 0) B) x + deriv ψ x *
        (restrict v ψ (diff (along e 1) B) x - restrict v ψ (diff (along e 0) B) x) := by
  have hB : AnalyticAt ℝ (Chain.eval v B) 0 := h.system.poly B
  have ht := graph_tends h
  filter_upwards [ht.eventually hB.eventually_analyticAt,h.curve.eventually_analyticAt,
    ht.eventually (direction_eval h.system B 0),ht.eventually (direction_eval h.system B 1)]
    with x hx hp he₀ he₁
  have hd := hx.differentiableAt.hasFDerivAt.comp_hasDerivAt x (graph_diff hp.differentiableAt)
  rw [map_add,map_smul,map_sub,he₀,he₁,smul_eq_mul] at hd
  exact hd.deriv


private theorem determinant {u₀ u₁ v₀ v₁ d : ℝ} (hu : u₀ + d * (u₁-u₀) = 0) :
    u₁ * v₀ + (-1) * (u₀ * v₁) = (u₁ - u₀) * (v₀ + d * (v₁-v₀)) := by
  linear_combination (v₀ - v₁) * hu

private theorem graph_step (h : Chart e A a v P ψ) (B : Poly) :
    restrict v ψ (tangent e A B) =ᶠ[𝓝 0] fun x =>
      (restrict v ψ (diff (along e 1) A) x - restrict v ψ (diff (along e 0) A) x) *
      deriv (restrict v ψ B) x := by
  have ht := graph_tends h
  have hz : restrict v ψ A =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually h.factor,h.solves] with x hx hp
    exact hx.trans (by rw [hp,mul_zero])
  filter_upwards [ht.eventually (negUnit_eval h.system),hz.deriv,graph_rule h A,graph_rule h B]
    with x hn hd ha hb
  rw [ha,deriv_const] at hd
  rw [hb]
  change value (atPoint v (path ψ x)) (tangent e A B) = _
  rw [tangent,value_append,times_value,times_value,times_value]
  unfold Chain.eval at hn
  rw [hn]
  exact determinant hd

theorem Chart.step (h : Chart e A a v P ψ) (B : Poly) :
    jet (restrict v ψ (tangent e A B)) =
      jet (fun x => restrict v ψ (diff (along e 1) A) x -
        restrict v ψ (diff (along e 0) A) x) * PowerSeries.derivative (jet (restrict v ψ B)) := by
  have hr (q : Poly) : AnalyticAt ℝ (restrict v ψ q) 0 :=
    (h.system.poly q).comp_of_eq (graph_analytic h) (graph_origin h)
  rw [jet_congr (graph_step h B), jet_mul ((hr _).fun_sub (hr _)) (hr B).deriv,
    jet_deriv (hr B)]

end Plane.Branch
