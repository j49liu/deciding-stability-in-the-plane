import Plane.ChooseRayDisk
import Plane.IsolateUpper

/-! # Effective selection of a transverse oriented ray and an isolating disk -/

namespace Plane.ChooseRay
open Isolates Euler Euler.Net Monodromy Evolution Filter
open Focal.Exact (algebraicNames)

theorem selection {g : Graph} {q : Tails} (hg : Isolates.Enumerable g)
    (hq : Tails.Enumerable q) :
    ∃ A : ℕ → ℕ → Bool → Prop,
      REPred (fun z : ℕ × ℕ × Bool => A z.1 z.2.1 z.2.2) ∧
      ∀ {e : ℕ} {F : ℂ → ℂ} {p : Isolates.Series} {f b : Evolution ℂ},
        Program algebraicNames.val g e (pointField F) p →
        Tails.Bounds q e (pointField F) p →
        f.Reverses b → f.Solves F → b.Solves (-F) → Continuous F → AnalyticAt ℝ F 0 →
        (∃ R > (0:ℝ), ∀ z, z ≠ 0 → ‖z‖ < R → F z ≠ 0) →
        NoDirection f → NoDirection b →
        (∀ n s, A e n s → Chosen f b F n s) ∧ ∃ s, ∀ᶠ n in atTop, A e n s := by
  obtain ⟨B,hB,hB'⟩ := lower_graph hg
  let A (e n : ℕ) (s : Bool) := Guard q B e n ∧ Pass algebraicNames.val g q e n s
  have ha : Primrec (fun z : ℕ × ℕ × Bool => (z.1,z.2.1)) :=
    Primrec.fst.pair (Primrec.fst.comp .snd)
  have hguard := Euler.pre (guard_re hq hB) ha
  refine ⟨A,both hguard (pass_re algebraicNames hg hq),?_⟩
  rintro e F p f b hp ht hr hd hb hc ha ⟨R,hR,hi⟩ hf hback
  obtain ⟨hl,he⟩ := hB' hp
  refine ⟨fun n s h => chosen hr hd hb hc ha hf hback
    (Guard.sound ht hl h.1) (Pass.sound hp ht h.2),?_⟩
  have h₁ := guard_complete ht (he (isolated_coords hp.zero hR hi))
  obtain ⟨s,hs⟩ := pass_complete hp ht (normal_nonzero hr hd hb hc ha hR hi hf hback)
  exact ⟨s,h₁.and hs⟩

end Plane.ChooseRay
