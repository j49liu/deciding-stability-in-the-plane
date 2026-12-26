import Plane.FocalSearch

/-! # Decisions relative to a center oracle for an indexed analytic family -/
noncomputable section
namespace Plane.Focal
open Return.Rotation Search

variable {α : Type} {A : Subalgebra ℚ (α → ℝ)} {F : ℕ → Vector α}
    {V : ℕ → Scalar α} {c : ℕ → α → ℝ} {a : α}
    {f : ℂ → ℂ}

theorem Recursion.center_stability (q : Recursion A F V c) (hf : Taylor F a f)
    (h : Return.Rotation.Field f) :
    Center (flow h) ↔ ODE.LS f ∧ ¬ ODE.LAS f := by
  constructor
  · intro hc
    obtain ⟨_,_,_,_,hs,ha,_,hi⟩ := h.returns
    exact ⟨(hs.mp (hi.mpr hc)).1,(ha.mp (hi.mpr hc)).1⟩
  · rintro ⟨hs,ha⟩
    have he (k : ℕ) : focal c a k = 0 := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        rcases lt_trichotomy (focal c a k) 0 with hlt|he|hgt
        · exact (ha ((q.signs hf h).1.mpr ⟨k,ih,hlt⟩)).elim
        · exact he
        · exact ((q.signs hf h).2.mpr ⟨k,ih,hgt⟩ hs).elim
    exact (q.center hf h).mpr fun i => he (i+1)

/-- Computable reflection of input indices and exact names of the jets suffice.
The predicates use integral-curve stability and periodicity of the local flow. -/
theorem Exact.equivalence (D : Exact) (o : Exact.Oracle)
    {G : ℕ → ℂ → ℂ} (h : ∀ e, Return.Rotation.Field (G e))
    (ha : ∀ e, ∃ p, HasFPowerSeriesAt (G e) p 0 ∧
      D.Accurate o e (diagonal (fun _ => p))) {s : ℕ → ℕ} (hs : Computable s)
    (hr : ∀ e, G (s e) = reflect (G e)) :
    let L := fun e => ODE.LS (G e)
    let B := fun e => ODE.LAS (G e)
    let C := fun e => Center (flow (h e))
    REPred B ∧ REPred (fun i => ¬ L i) ∧
      Relative C B ∧ Relative C L ∧ Relative B C ∧ Relative L C := by
  intro L B C
  obtain ⟨P,Q,hP,hQ,he⟩ := D.uniform_series o (S := fun _ => True) (f := G)
    (fun e _ => h e) (fun e _ => ha e)
  have hb : REPred B := hP.of_eq fun e => (he e trivial).1
  have hl : REPred (fun i => ¬ L i) := hQ.of_eq fun e => (he e trivial).2
  refine ⟨hb,hl,oracle_equivalence hl hb hs (fun _ hb => hb.1) ?_ ?_ ?_⟩
  · intro e
    obtain ⟨p,hp,hF⟩ := ha e
    have hj := linear_jet (g := fun _ : Unit => G e) (p := fun _ => p)
      (fun _ => hp) (fun _ => (h e).linear)
    obtain ⟨_,_,q⟩ := all_orders hj hF.field
    exact q.center_stability (a := ()) (Taylor.of_series hp (h e).zero (fun _ _ => rfl)) (h e)
  · intro e
    obtain ⟨_,_,_,_,hl,_,_,hi⟩ := (h e).returns
    dsimp only [L]
    rw [hr]
    exact hi.symm.trans hl
  · intro e
    obtain ⟨_,_,_,_,_,ha,_,hi⟩ := (h e).returns
    dsimp only [B]
    rw [hr]
    exact hi.symm.trans ha

end Plane.Focal
