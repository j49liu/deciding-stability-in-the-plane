import Plane.BlowupJetDecision

/-!
# Adapted points on a smooth branch and at a corner

We use the local tangency conditions for regular points. At a
singularity the test uses distinct eigenvalues and the exclusion of
positive rational quotients, allowing one zero eigenvalue.
-/
noncomputable section
namespace Plane.BlowupJet.Eigen
open AlgebraicSeries Euler Euler.Net Filter Topology
open Isolates (Graph)

def InvX (F : LocalMap) := ∀ᶠ v in 𝓝 (0:ℝ), F ![0,v] 0 = 0
def InvY (F : LocalMap) := ∀ᶠ u in 𝓝 (0:ℝ), F ![u,0] 1 = 0

def LocalTest (b : Bool) (X Y : Prop) (F : LocalMap) :=
  (F 0 = 0 ∧ X ∧ (b = true → Y) ∧ Reduced F) ∨
    (F 0 ≠ 0 ∧ (if b then (X ∧ F 0 1 ≠ 0) ∨ (Y ∧ F 0 0 ≠ 0)
                else X ∨ F 0 0 ≠ 0))

def Adapted (b : Bool) (F : LocalMap) := LocalTest b (InvX F) (InvY F) F

variable {g : Graph}

private theorem constant (P : Prop) : Answers g (fun _ => P) := by
  classical
  have hp (P : Prop) : REPred (fun _ : ℕ => P) := by
    have h : PrimrecPred (fun _ : ℕ => P) := ⟨fun _ => inferInstance, Primrec.const (decide P)⟩
    exact h.computablePred.to_re
  exact ⟨_,_,hp P,hp (¬ P),fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem local_test (hg : Isolates.Enumerable g) (b x y : Bool) :
    Answers g (LocalTest b (x = true) (y = true)) := by
  have hs := (vanishes hg).and ((constant (x = true)).and
    ((constant (b = true → y = true)).and (reduced hg)))
  apply hs.or
  apply (vanishes hg).not.and
  cases b
  · exact (constant (x = true)).or (transverse hg 0)
  · exact ((constant (x = true)).and (transverse hg 1)).or
      ((constant (y = true)).and (transverse hg 0))

private theorem bool_re {α : Type} [Primcodable α] {P : Bool → α → Prop}
    (h : ∀ b, REPred (P b)) : REPred (fun p : Bool × α => P p.1 p.2) := by
  have hi (b : Bool) := both
    (Primrec.eq.comp (Primrec.fst (α := Bool) (β := α)) (.const b)).computablePred.to_re
    (Euler.pre (h b) .snd)
  apply (either (hi false) (hi true)).of_eq
  rintro ⟨b,a⟩
  cases b <;> simp

abbrev Input := Bool × Bool × Bool × ℕ

/-- A single pair of enumerable predicates works for smooth points and
corners. The three bits encode the presence of the second branch and
the invariance of the two branches. The last bit is ignored away from
a corner. -/
theorem adapted (hg : Isolates.Enumerable g) :
    ∃ Y N : Input → Prop, REPred Y ∧ REPred N ∧
      ∀ {e A F}, Coefficients g e A → HasFPowerSeriesAt F (series A) 0 →
        ∀ (b x y : Bool), (x = true ↔ InvX F) → (b = true → (y = true ↔ InvY F)) →
          (Y (b,x,y,e) ↔ Adapted b F) ∧ (N (b,x,y,e) ↔ ¬ Adapted b F) := by
  choose Y N hY hN h using local_test hg
  refine ⟨fun p => Y p.1 p.2.1 p.2.2.1 p.2.2.2,fun p => N p.1 p.2.1 p.2.2.1 p.2.2.2,?_,?_,?_⟩
  · exact bool_re (P := fun b (p : Bool × Bool × ℕ) => Y b p.1 p.2.1 p.2.2) fun b =>
      bool_re (P := fun x (p : Bool × ℕ) => Y b x p.1 p.2) fun x => bool_re (hY b x)
  · exact bool_re (P := fun b (p : Bool × Bool × ℕ) => N b p.1 p.2.1 p.2.2) fun b =>
      bool_re (P := fun x (p : Bool × ℕ) => N b x p.1 p.2) fun x => bool_re (hN b x)
  intro e A F he hf b x y hx hy
  have ht := h b x y he hf
  cases b
  · simpa [Adapted,LocalTest,hx] using ht
  · simpa [Adapted,LocalTest,hx,hy rfl] using ht

end Plane.BlowupJet.Eigen
