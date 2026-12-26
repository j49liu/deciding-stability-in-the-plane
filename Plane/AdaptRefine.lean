import Plane.AdaptLinear
import Plane.FoliateReduce

/-! # Refining the resonant leaves of a real resolution -/

noncomputable section
namespace Plane.Foliate
open Euler.Net BlowupJet
open Resolve (Jet Expansion)

variable {A : Jet} {F : Pt → Pt} {b : Bool} {p q n : ℕ} {t : ℝ}

theorem Ratio.refine (h : Ratio A p q t) (hf : Expansion A F) (ha : Alone F)
    (ht : Terminal A b) (hz : A (0,0) = 0) (hn : p + q = n) : Refined A F b := by
  induction n using Nat.strong_induction_on generalizing A F b p q t with
  | h n ih =>
    choose m G hs using steps hf ha
    refine .split m G hs ?_
    intro s c hc
    have hu := h.child_terminal ht hz hc (hs s c).leading
    by_cases hy : child A s c (m s c) (0,0) = 0
    · by_cases hr : Resonant (child A s c (m s c))
      · obtain ⟨r,u,w,hl,hv⟩ := h.decrease ht hz hc (hs s c).leading hy hr
        exact ih _ (hl.trans_eq hn) hv (hs s c).expansion ((hs s c).alone ha) hu hy rfl
      exact .stop ⟨hu,fun _ => hr⟩
    exact .stop ⟨hu,fun hh => (hy hh).elim⟩

theorem Terminal.refine (ht : Terminal A b) (hf : Expansion A F) (ha : Alone F) :
    Refined A F b := by
  by_cases hz : A (0,0) = 0
  · by_cases hr : Resonant A
    · obtain ⟨p,q,t,hp,hq,hu,hx,hy⟩ := hr
      have h : Ratio A p q t := ⟨hp,hq,hu,hx,hy⟩
      exact h.refine hf ha ht hz rfl
    exact .stop ⟨ht,fun _ => hr⟩
  exact .stop ⟨ht,fun hh => (hz hh).elim⟩

theorem Reduced.refine (h : Reduced A F b) (hf : Expansion A F) (ha : Alone F) :
    Refined A F b := by
  induction h with
  | stop ht => exact ht.refine hf ha
  | split m G hs _ ih =>
    exact .split m G hs fun s c hc => ih s c hc (hs s c).expansion ((hs s c).alone ha)

theorem Refined.reduced (h : Refined A F b) : Reduced A F b := by
  induction h with
  | stop ht => exact .stop ht.1
  | split m G hs _ ih => exact .split m G hs ih

theorem adapted_reduction (hf : Expansion A F) (ha : Alone F) (b : Bool) :
    Refined A F b :=
  (reduction hf ha b).refine hf ha

end Plane.Foliate
