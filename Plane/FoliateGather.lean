import Plane.FoliateInterval
import Plane.FoliateValid

/-!
# Exhausting all directions by finitely many signed checks

A point on a cut is sampled exactly. On each open interval the
transverse component and all incident-side tests have constant sign.
-/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Axis Grid
open Resolve (Jet Expansion)
open Focal.Exact (algebraicNames)

variable {A : Jet} {F : Pt → Pt} {e : ℕ} {z : Bool}
    {P : Bool → ℕ → Bool → Prop} {Q : Bool → ℝ → Bool → Prop}

def VariesOnlyAt (e : ℕ) (Q : Bool → ℝ → Bool → Prop) :=
  ∀ {L m inv}, Cover false e m inv L → ∀ {x y}, Same L x y → ∀ u,
    (Q false x u ↔ Q false y u)

theorem sample_iff {L : Labels} {m : ℕ} {inv : Bool} {w : List ℕ}
    (hc : Cover false e m inv L) (hw : Full L w) (hq : VariesOnlyAt e Q) :
    (∃ s c, (s = true → c = 0) ∧ ∃ u, Q s c u) ↔
      (∃ k ∈ w, ∃ u, Q false (algebraicNames.val k) u) ∨
        (∃ u, Q true (algebraicNames.val origin) u) := by
  constructor
  · rintro ⟨s,c,hs,u,hu⟩
    cases s
    · obtain ⟨y,⟨k,hk,rfl⟩,hy⟩ := hw.sample c
      exact .inl ⟨k,hk,u,(hq hc hy u).mp hu⟩
    · rw [hs rfl] at hu
      exact .inr ⟨u,by rwa [origin_eq]⟩
  · rintro (⟨k,_,u,hu⟩|⟨u,hu⟩)
    · exact ⟨false,_,by simp,u,hu⟩
    · exact ⟨true,_,fun _ => origin_eq,u,hu⟩

theorem gather_iff (he : Coefficients machine e A) (hn : A ≠ 0)
    (hp : ∀ s k u, (s = true → algebraicNames.val k = 0) →
      (P s k u ↔ answer z (Q s (algebraicNames.val k) u)))
    (hq : VariesOnlyAt e Q) :
    gather z e P ↔ answer z (∃ s c, (s = true → c = 0) ∧ ∃ u, Q s c u) := by
  have hf (k : ℕ) (u : Bool) := hp false k u (by simp)
  have ht (u : Bool) := hp true origin u (by simp)
  have hu {L m inv w} (hc : Cover false e m inv L) (hw : Full L w) :
      (if z then (∃ k ∈ w, ∃ u, P false k u) ∨ (∃ u, P true origin u)
       else (∀ k ∈ w, ∀ u, P false k u) ∧ (∀ u, P true origin u)) ↔
      answer z (∃ s c, (s = true → c = 0) ∧ ∃ u, Q s c u) := by
    rw [sample_iff hc hw hq]
    cases z <;> simp only [hf,ht,answer,Bool.false_eq_true,ite_true,ite_false,
      not_or,not_exists,not_and]
  constructor
  · rintro ⟨m,L,w,hh,hw,h⟩
    exact hh.elim (fun hc => (hu hc hw).mp h) (fun hc => (hu hc hw).mp h)
  intro h
  obtain ⟨m,i,L,hi⟩ := cover_exists he hn false
  obtain ⟨w,hw⟩ := exists_full L
  refine ⟨m,L,w,?_,hw,(hu hi hw).mpr h⟩
  cases i
  · exact .inr hi
  · exact .inl hi


variable {m : Bool → ℝ → ℕ} {G : Bool → ℝ → Pt → Pt}

theorem region_constant (he : Coefficients machine e A) (ha : Alone F)
    (hs : ∀ s c, Step A F s c (m s c) (G s c)) (b r i j : Bool) :
    VariesOnlyAt e (fun s c u =>
      compatible b i j s c u ∧ Incoming (G s c) (sign r * orientation s u (m s c))
        (region (old b s c) u (retained i j s u))) := by
  intro L d inv h x y hh u
  exact and_congr (hh.allowed ..)
    (hh.incoming h he ha (hs false) (sign_ne r) u _ (by intro c hc; simp [old,hc]))

theorem root_constant (he : Coefficients machine e A) (ha : Alone F)
    (hs : ∀ s c, Step A F s c (m s c) (G s c)) :
    VariesOnlyAt e (fun s c u =>
      Incoming (G s c) (orientation s u (m s c)) (region false u false)) := by
  intro L d inv h x y hh u
  simpa only [one_mul] using hh.incoming h he ha (hs false) one_ne_zero u false
    (corner := fun _ => false) (fun _ _ => rfl)

theorem nonzero (ha : Alone F) (hf : Expansion A F) : A ≠ 0 := by
  obtain ⟨i,hi⟩ := ha.axis hf false
  exact fun he => hi (congrFun he _)

end Plane.Foliate
