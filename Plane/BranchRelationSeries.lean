import Plane.BranchRestrict

/-! # Restricting monic relations to analytic graphs -/
noncomputable section
namespace Plane.Branch
open Chain Euler.Net Filter Topology Finset

theorem coeffPoly_pr {α : Type} [Primcodable α] {C : α → List Poly} {m i : α → ℕ}
    (hc : Primrec C) (hm : Primrec m) (hi : Primrec i) :
    Primrec (fun x => coeffPoly (C x) (m x) (i x)) :=
  Primrec.ite (Primrec.eq.comp hi hm) (.const [[]]) ((Primrec.list_getD []).comp hc hi)

theorem coeffPoly_top (C : List Poly) (m : ℕ) (v : ℕ → Pt → ℝ) (ψ : ℝ → ℝ) :
    jet (restrict v ψ (coeffPoly C m m)) = 1 := by
  rw [← jet_one]
  refine congrArg jet (funext ?_)
  intro t
  simp [coeffPoly, restrict, Chain.eval, value, Chain.word]

variable {e a m : ℕ} {v : ℕ → Pt → ℝ} {ψ : ℝ → ℝ} {d : Poly → Poly}
  {u : PowerSeries ℝ} {p : Poly} {C : List Poly}

private theorem graph_analytic (hψ : AnalyticAt ℝ ψ 0) :
    AnalyticAt ℝ (fun t : ℝ => (![t, ψ t] : Pt)) 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_id
  · exact hψ

private theorem graph_zero (h0 : ψ 0 = 0) : (![0, ψ 0] : Pt) = 0 := by
  funext i
  fin_cases i <;> simp [h0]

theorem restrict_analytic (hs : Chain.System e v) (hψ : AnalyticAt ℝ ψ 0)
    (h0 : ψ 0 = 0) (q : Poly) : AnalyticAt ℝ (restrict v ψ q) 0 :=
  (hs.poly q).comp_of_eq (graph_analytic hψ) (graph_zero h0)

private theorem jet_nil (v : ℕ → Pt → ℝ) (ψ : ℝ → ℝ) : jet (restrict v ψ []) = 0 :=
  (jet_zero (f := fun _ => 0) analyticAt_const).mpr (Eventually.of_forall fun _ => rfl)

private theorem jet_append (hs : Chain.System e v) (hψ : AnalyticAt ℝ ψ 0)
    (h0 : ψ 0 = 0) (q r : Poly) :
    jet (restrict v ψ (q ++ r)) = jet (restrict v ψ q) + jet (restrict v ψ r) := by
  rw [← jet_add (restrict_analytic hs hψ h0 q) (restrict_analytic hs hψ h0 r)]
  exact congrArg jet (funext fun _ => value_append ..)

private theorem jet_times (hs : Chain.System e v) (hψ : AnalyticAt ℝ ψ 0)
    (h0 : ψ 0 = 0) (q r : Poly) :
    jet (restrict v ψ (times q r)) = jet (restrict v ψ q) * jet (restrict v ψ r) := by
  rw [← jet_mul (restrict_analytic hs hψ h0 q) (restrict_analytic hs hψ h0 r)]
  exact congrArg jet (funext fun _ => times_value ..)

private theorem jet_combo (hs : Chain.System e v) (hψ : AnalyticAt ℝ ψ 0)
    (h0 : ψ 0 = 0) (q : ℕ → Poly) (C : List Poly) (m : ℕ) :
    jet (restrict v ψ (combo ((List.range m).map q) C)) =
      ∑ i ∈ range m, jet (restrict v ψ (C.getD i [])) * jet (restrict v ψ (q i)) := by
  induction m generalizing C q with
  | zero => simp [combo, jet_nil]
  | succ m ih =>
    cases C with
    | nil => simp [combo, jet_nil]
    | cons r C =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, sum_range_succ']
      change jet (restrict v ψ (times (q 0) r ++ combo ((List.range m).map (q ∘ Nat.succ)) C)) = _
      rw [jet_append hs hψ h0, jet_times hs hψ h0, ih, add_comm, mul_comm]
      simp only [List.getD_cons_succ, Function.comp_def, List.getD_cons_zero]

theorem relation (hs : Chain.System e v) (hψ : AnalyticAt ℝ ψ 0) (h0 : ψ 0 = 0)
    (hd : ∀ q, jet (restrict v ψ (d q)) = Return.Indicial.step a u (jet (restrict v ψ q)))
    (hm : Chain.Monic e d p m C) :
    Return.Indicial.Relation m a (fun i => jet (restrict v ψ (coeffPoly C m i))) u
      (jet (restrict v ψ p)) := by
  have ht := (graph_analytic hψ).continuousAt.tendsto
  rw [graph_zero h0] at ht
  have hz : jet (restrict v ψ (d^[m] p ++ combo (Chain.prefix d p m) C)) =
      jet (restrict v ψ []) := jet_congr (ht.eventually (hs.equal hm))
  rw [jet_nil, jet_append hs hψ h0, Chain.prefix, jet_combo hs hψ h0, add_comm] at hz
  have h : Function.Semiconj (fun q => jet (restrict v ψ q)) d (Return.Indicial.step a u) := hd
  unfold Return.Indicial.Relation
  simp only [sum_range_succ, coeffPoly_top, one_mul]
  rw [← hz]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) ((h.iterate_right m p).symm)
  intro i hi
  rw [coeffPoly, ite_eq_right (ne_of_lt (mem_range.mp hi))]
  exact congrArg (jet (restrict v ψ (C.getD i [])) * ·) (h.iterate_right i p).symm

end Plane.Branch
