import Plane.SlitProgram
import Plane.ChooseRayCycles

/-!
# Stability predictions on the monodromic promise

All conclusions concern the input evolution in its original orientation.
Only the predictor requires local nonaccumulation.
-/

namespace Plane.ChooseRay.Names
open Filter Set Topology Return Return.Predictor

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

theorem center (h : Names D f b F) :
    ∃ A, REPred A ∧ ∀ i, D i → (A i ↔ ¬ ((f i).LS ∧ Rotation.Center (f i))) := by
  obtain ⟨s,a,P,S,ha,_⟩ := h.interval
  obtain ⟨A,hA,hc⟩ := S.center ha (fun i hi => turn_reverse (s i) (h.reverse i hi))
  refine ⟨A,hA,fun i hi => ?_⟩
  rw [hc i hi,turn_ls,turn_center]

theorem predictions (h : Names D f b F) (hn : ∀ i, D i → NoSmallIsolated (f i)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ i, D i →
      ∀ᶠ n in atTop, Correct (f i).LS (f i).LAS (G i n) := by
  obtain ⟨s,a,P,S,ha,_⟩ := h.interval
  obtain ⟨G,hG,hc⟩ := S.analytic_predictions ha (fun i hi => turn_reverse (s i) (h.reverse i hi))
    (fun i hi => turn_noSmall _ (hn i hi))
  refine ⟨G,hG,fun i hi => ?_⟩
  simpa only [Correct,turn_ls,turn_las] using hc i hi

end Plane.ChooseRay.Names
