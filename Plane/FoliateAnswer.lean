import Plane.FoliateGather
import Plane.FoliateVisit

/-!
# Correctness of the signed recursion

At a terminal point use only the local test. Elsewhere test the finite
set of directions chosen by the certificate and descend one level.
-/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet
open Resolve (Jet Expansion)
open Eigen (Input)

variable {A : Jet} {F : Pt → Pt} {e n : ℕ} {Y Z : State → Prop}
    {z b x y : Bool} {m : Bool → ℝ → ℕ} {G : Bool → ℝ → Pt → Pt}

theorem Valid.walk_iff (h : Valid z n Y) (he : Coefficients machine e A)
    (hf : Expansion A F) (ha : Alone F)
    (hx : x = true ↔ Inv A false) (hy : b = true → (y = true ↔ Inv A true))
    (hs : ∀ s c, Step A F s c (m s c) (G s c))
    (hl : ∀ s c, (s = true → c = 0) →
      Level n (child A s c (m s c)) (G s c) (old b s c))
    (r i j : Bool) :
    walk z Y ((b,x,y,e),r,i,j) ↔ answer z (Incoming F (sign r) (region b i j)) := by
  rw [region_step hf hs,walk]
  refine gather_iff he (nonzero ha hf) ?_ (region_constant he ha hs b r i j)
  intro s k u hc
  have hv := h.visit_iff he ha hx hy (hs s _) hc (hl s _ hc) r i j u
  rw [hv]
  cases z <;> simp only [answer,allowed,Bool.false_eq_true,ite_false,ite_true,not_and_or]

theorem Valid.start_iff (h : Valid z n Y) (he : Coefficients machine e A)
    (hf : Expansion A F) (ha : Alone F) (hz : F 0 = 0)
    (hs : ∀ s c, Step A F s c (m s c) (G s c))
    (hl : ∀ s c, (s = true → c = 0) → Level n (child A s c (m s c)) (G s c) false) :
    start z Y e ↔ answer z (Characteristic (complexify F)) := by
  rw [root_step hf hz hs,start]
  exact gather_iff he (nonzero ha hf)
    (fun s _ u hc => h.root_iff he ha (hs s _) (hl s _ hc) u) (root_constant he ha hs)

theorem Endpoint.valid (h : Endpoint z Z) {yes no : Input → Prop}
    (hy : Correct yes Terminal) (hn : Correct no (fun A b => ¬Terminal A b))
    (n : ℕ) : Valid z n ((extendWalk z yes no Z)^[n] Z) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro e A F he hf ha b x y r i j hx hv hl
    rw [Function.iterate_succ_apply',extendWalk,hy he b x y hx hv,hn he b x y hx hv]
    by_cases ht : Terminal A b
    · simp only [ht,true_and,not_true_eq_false,false_and,or_false]
      exact h he hf ha b x y r i j hx hv ht
    simp only [ht,false_and,not_false_eq_true,true_and,false_or]
    rw [Level] at hl
    obtain ⟨m,G,hs,hh⟩ := hl.resolve_left ht
    exact ih.walk_iff he hf ha hx hv hs hh r i j

end Plane.Foliate
