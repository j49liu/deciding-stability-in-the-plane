import Plane.ProjectLocalSound
import Plane.PoleProjectPrepare

/-! # Existence of a local certificate with the correct sign -/
noncomputable section
namespace Plane.Isolates.Level.Project
open Polynomial Set
open Focal.Exact (algebraic_range)
variable {p : Code}

theorem edges_of_not (h : ¬ Edge p) :
    (represent p).eval 0 ≠ 0 ∧ (represent p).eval 1 ≠ 0 := by
  constructor
  · intro he
    refine h (.inl fun t => ?_)
    let f := eval₂RingHom κ t
    change eval₂ f 0 (represent p) = 0
    simpa only [_root_.map_zero,he] using (eval₂_at_apply (p := represent p) f 0)
  · intro he
    refine h (.inr fun t => ?_)
    let f := eval₂RingHom κ t
    change eval₂ f 1 (represent p) = 0
    simpa only [_root_.map_one,_root_.map_zero,he] using (eval₂_at_apply (p := represent p) f 1)

theorem local_data (h : ¬ Edge p) :
    ∃ q d E n, Power p q d n ∧ Power q p E 1 ∧ Squarefree (represent q) ∧ ¬ Edge q := by
  have hn : represent p ≠ 0 := fun he => (edges_of_not h).1 (by rw [he,eval_zero])
  obtain ⟨Q,n,hs,⟨D,hD⟩,⟨M,hM⟩⟩ := exists_squarefree_dvd_pow_of_ne_zero hn
  obtain ⟨q,rfl⟩ := onto Q
  obtain ⟨d,rfl⟩ := onto M
  obtain ⟨E,rfl⟩ := onto D
  have he : Power q p E 1 := by
    intro t u
    unfold run
    rw [pow_one,hD,_root_.map_mul]
  refine ⟨q,d,E,n,?_,he,hs,?_⟩
  · intro t u
    unfold run
    rw [← _root_.map_pow,hM,_root_.map_mul]
  rintro (h₀|h₁)
  · exact h (.inl fun t => by simpa [h₀] using he t 0)
  exact h (.inr fun t => by simpa [h₁] using he t 1)


theorem alternatives (p : Code) : Edge p ∨ LocalCheck p true ∨ LocalCheck p false := by
  by_cases h : Edge p
  · exact .inl h
  obtain ⟨q,d,E,n,hd,he,hs,hq⟩ := local_data h
  obtain ⟨h₀,h₁⟩ := edges_of_not hq
  obtain ⟨A,B,r,L,hb,hr⟩ := project_of_edges h₀ h₁ hs
  obtain ⟨i,hi⟩ := exists_small L
  by_cases hz : ∀ u ∈ unit, run q (read i) u ≠ 0
  · exact .inr (.inl ⟨q,d,E,n,A,B,r,L,i,hd,he,hb,hr,hi,hz⟩)
  have ht := mt (fiber_alg q i) hz
  push Not at ht
  obtain ⟨u,hu,ha,hv⟩ := ht
  obtain ⟨j,rfl⟩ := (algebraic_range u).mpr ha
  refine .inr (.inr ⟨q,d,E,n,A,B,r,L,i,hd,he,hb,hr,hi,?_⟩)
  exact ⟨j,hu,hv⟩

end Plane.Isolates.Level.Project
