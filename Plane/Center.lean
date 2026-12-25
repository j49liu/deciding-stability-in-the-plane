import Plane.RotationSection
import Plane.CenterAlgorithms

/-! # Center recognition by two stability queries -/
namespace Plane.Return.Rotation
open Scalar Search Filter Set Topology

variable {F : ℂ → ℂ}

theorem Field.characterize (h : Field F) :
    (Center (flow h) ↔ ODE.LS F ∧ ¬ODE.LAS F) ∧
    (Center (flow h) ↔ ODE.LS F ∧ ODE.LS (reflect F)) ∧
    (Center (flow h) ↔ ¬ODE.LAS F ∧ ¬ODE.LAS (reflect F)) := by
  obtain ⟨P,a,⟨s⟩,ha,hl,ht,_,hc⟩ := h.returns
  have he : (Near fun r => P r = r) ↔ Center (flow h) := hc
  refine ⟨?_,he.symm.trans hl,he.symm.trans ht⟩
  have hh := LocalFlow.realizes_lip h.lip h.zero
  rw [← he,← hh.ls,← hh.las,s.ls_iff,s.las_iff,s.germ.stable_not_attractive]
  refine ⟨Near.often,fun ho => ?_⟩
  rcases ha.eventually_eq_or_eventually_ne analyticAt_id with heq|hne
  · exact near_iff.mpr (heq.filter_mono nhdsWithin_le_nhds)
  · have hu : Near fun r => P r ≠ r :=
      near_iff.mpr (hne.filter_mono (nhdsGT_le_nhdsNE _))
    exact (not_often_iff.mpr hu ho).elim

theorem center_queries {X : ℕ → ℂ → ℂ} (h : ∀ e, Field (X e))
    {s : ℕ → ℕ} (hs : Computable s) (he : ∀ e, X (s e) = reflect (X e)) :
    Relative (fun i => Center (flow (h i))) (fun i => ODE.LAS (X i)) ∧
    Relative (fun i => Center (flow (h i))) (fun i => ODE.LS (X i)) := by
  constructor
  · refine two_calls (C := fun _ => True) ⟨fun _ => isTrue trivial,Computable.const true⟩ hs
      (fun i => ?_)
    simp only [he,true_and,not_or]
    exact (h i).characterize.2.2
  · open Rates in
      have hq : Algorithm (fun _ : Unit => bit (fun i => ODE.LS (X i)))
          (fun _ i => (bit (fun j => ODE.LS (X j)) i,bit (fun j => ODE.LS (X j)) (s i))) :=
        Algorithm.query.pair (Algorithm.query.comp (.base hs))
      apply (hq.map Primrec.nat_mul).of_eq
      intro _ i
      have hv := (h i).characterize.2.1
      rw [← he] at hv
      by_cases a : ODE.LS (X i) <;> by_cases b : ODE.LS (X (s i)) <;> simp [bit,hv,a,b]

/-- The tests are required only up to and including the first nonzero
coefficient of an actual first-return displacement. -/
def Focal (h : Field F) (Z L R : ℕ → Prop) :=
  ∃ (m : MapData h) (p : Series), HasFPowerSeriesAt (fun r => m.P r - r) p 0 ∧ Tests p Z L R

theorem semidecisions {X : ℕ → ℂ → ℂ} (h : ∀ e, Field (X e))
    {Z L R : ℕ → ℕ → Prop} (hz : Enumerable Z) (hl : Enumerable L) (hr : Enumerable R)
    (ht : ∀ e, Focal (h e) (Z e) (L e) (R e)) :
    REPred (fun e => ODE.LAS (X e)) ∧ REPred (fun e => ¬ODE.LS (X e)) := by
  choose m p hp h' using ht
  choose a S _ _ _ using fun i => (m i).section_exists
  obtain ⟨A,B,hA,hB,he⟩ := enumerable_signs (fun e => flow (h e))
    (fun _ => True) (fun e => (m e).P) a p (fun e _ => S e) (fun e _ => hp e)
    hz hl hr (fun e _ => h' e)
  have H (e : ℕ) : ODE.Realizes (flow (h e)) (X e) :=
    LocalFlow.realizes_lip (h e).lip (h e).zero
  exact ⟨hA.of_eq (fun e => (he e trivial).1.trans (H e).las),
    hB.of_eq (fun e => (he e trivial).2.trans (not_congr (H e).ls))⟩

theorem center_equivalence {X : ℕ → ℂ → ℂ} (h : ∀ e, Field (X e))
    {s : ℕ → ℕ} (hs : Computable s) (he : ∀ e, X (s e) = reflect (X e))
    {Z L R : ℕ → ℕ → Prop} (hz : Enumerable Z) (hl : Enumerable L) (hr : Enumerable R)
    (ht : ∀ e, Focal (h e) (Z e) (L e) (R e)) :
    Relative (fun i => Center (flow (h i))) (fun i => ODE.LAS (X i)) ∧
    Relative (fun i => Center (flow (h i))) (fun i => ODE.LS (X i)) ∧
    Relative (fun i => ODE.LAS (X i)) (fun i => Center (flow (h i))) ∧
    Relative (fun i => ODE.LS (X i)) (fun i => Center (flow (h i))) := by
  obtain ⟨ha,hb⟩ := semidecisions h hz hl hr ht
  exact oracle_equivalence hb ha hs (fun _ => And.left) (fun e => (h e).characterize.1)
    (fun e => by rw [he]; exact (h e).characterize.2.1)
    (fun e => by rw [he]; exact (h e).characterize.2.2)

end Plane.Return.Rotation
