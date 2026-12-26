import Plane.PassageSystemFlow
import Plane.PassageSystemChain
import Plane.SlitMonodromic

/-!
# Stability from finiteness of an auxiliary passage system

The section used in the finiteness argument can differ from the one
chosen by the prediction algorithm. The auxiliary system need not be
computable, and no numerical bound on its isolated solutions is needed.
-/

namespace Plane.Return.PassageSystem
open Set Filter Topology Predictor

variable {E : Type*} [NormedAddCommGroup E] {f : Evolution E}

def Presentation (f : Evolution E) : Prop :=
  ∃ (P : ℝ → ℝ) (a : ℝ) (s : AnalyticSection f P a)
    (n : ℕ) (S : PassageSystem n) (T : ∀ i, (S.edge i).Transit) (L : S.last.Transit),
    ContinuousOn s.time (Ioo 0 a) ∧ P =ᶠ[𝓝[>] 0] circuit T L ∧ S.isolated.Finite

theorem Presentation.noSmall (h : Presentation f) : NoSmallIsolated f := by
  obtain ⟨_,_,s,_,S,T,L,ht,he,hf⟩ := h
  exact S.nonaccumulation s ht (close_circuit T L he) hf

end Plane.Return.PassageSystem

namespace Plane.ChooseRay.Names
open Filter Return Return.Predictor

theorem passage_predictions {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}
    (h : Names D f b F) (hs : ∀ i, D i → PassageSystem.Presentation (f i)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ i, D i →
      ∀ᶠ n in atTop, Correct (f i).LS (f i).LAS (G i n) :=
  h.predictions (fun i hi => (hs i hi).noSmall)

end Plane.ChooseRay.Names
