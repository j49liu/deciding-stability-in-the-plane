import Plane.FoliateTree

/-!
# Reduction at corners

A counterexample of smallest rank cannot be a corner. At a free point
of that rank a further unsuccessful blow-up must stay free.
-/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Resolve Filter Topology

structure Stuck (A : Jet) (F : Pt → Pt) (b : Bool) : Prop where
  expansion : Expansion A F
  alone : Alone F
  fail : ¬ Reduced A F b

def Lower (n : ℕ) :=
  (∀ {A F i a}, Stuck A F false → Contact A false i a → n ≤ freeRank i a) ∧
  (∀ {A F i j a b}, Stuck A F true → Contact A false i a → Contact A true j b →
    n ≤ rank (special A) i j a b)

variable {A : Jet} {F G : Pt → Pt} {b i j s : Bool} {a t d m n : ℕ} {c : ℝ}

theorem Stuck.hard (h : Stuck A F b) : ¬Terminal A b := fun ht => h.fail (.stop ht)

theorem Stuck.order (h : Stuck A F b) : ∃ d, Order A d := by
  obtain ⟨i,hi⟩ := h.alone.axis h.expansion false
  exact order_exists (fun he => hi (congrFun he _))

theorem steps (hf : Expansion A F) (ha : Alone F) (s : Bool) (c : ℝ) :
    ∃ m G, Step A F s c m G := by
  obtain ⟨i,hi⟩ := ha.axis hf false
  obtain ⟨m,G,hl,_,hg,ht⟩ := maximal_lift s c hf (fun he => hi (congrFun he _))
  exact ⟨m,G,hl,hg,ht.mono fun _ hh => hh.1⟩

theorem Stuck.next (h : Stuck A F b) :
    ∃ s c m G, (s = true → c = 0) ∧ Step A F s c m G ∧
      Stuck (child A s c m) G (old b s c) := by
  choose m G hg using steps h.expansion h.alone
  have hh : ¬∀ s c, (s = true → c = 0) →
      Reduced (child A s c (m s c)) (G s c) (old b s c) :=
    fun hh => h.fail (.split m G hg hh)
  push Not at hh
  obtain ⟨s,c,hc,he⟩ := hh
  exact ⟨s,c,_,_,hc,hg s c,(hg s c).expansion,(hg s c).alone h.alone,he⟩

theorem advance (h : Step A F s c m G) (ho : Order A d) :
    ∃ k p, Contact (child A s c m) false k p ∧ Fresh k p d m ∧
      (k = true → Inv A s → p ≤ d) ∧ (k = true → c ≠ 0 → Inv A (!s) → p ≤ d) ∧
      (k = true → c ≠ 0 → Inv A s → Inv A (!s) → p < d) := by
  obtain ⟨k,p,hc,hr⟩ := new_contact h.leading ho
  refine ⟨k,p,hc,?_⟩
  cases k <;> simpa [Fresh,and_assoc] using hr

theorem retain_impossible (hx : Contact A s i a) (hy : Contact A (!s) j t)
    (ho : Order A d) (hh : Unresolved i j a t d) (hs : Step A F s 0 m G)
    (hg : Stuck (child A s 0 m) G true) (hn : Lower (rank (special A) i j a t)) :
    False := by
  obtain ⟨k,p,hp,hk,hl,_⟩ := advance hs ho
  obtain ⟨q,hq,he⟩ := retained_contact hs.leading hy
  obtain ⟨d',ho'⟩ := hg.order
  have hc := corner_hard hp hq ho' hg.hard
  exact (not_lt_of_ge (hn.2 hg hp hq)) (corner_corner hh (hx.order ho) hk he
    (fun hi hu => hl hu (hx.flag.mp hi)) hc.2)

theorem not_corner (h : Stuck A F true) (hx : Contact A false i a) (hy : Contact A true j t)
    (hn : Lower (rank (special A) i j a t)) : False := by
  obtain ⟨d,ho⟩ := h.order
  have hh := corner_hard hx hy ho h.hard
  obtain ⟨s,c,m,G,hc,hs,hg⟩ := h.next
  cases s with
  | true =>
    obtain rfl := hc rfl
    rw [symmetric] at hn
    exact retain_impossible hy hx ho hh.symm hs hg hn
  | false =>
    by_cases hz : c = 0
    · subst c
      simp [old] at hg
      exact retain_impossible hx hy ho hh hs hg hn
    simp [old,hz] at hg
    obtain ⟨k,p,hp,hk,hl,hr,hu⟩ := advance hs ho
    have ht := (free_hard hp hg.hard).1
    apply (not_lt_of_ge (hn.1 hg hp))
    apply corner_free hh (hx.order ho) (hy.order ho) hk ht
    · intro hv hi
      exact hi.elim (fun hi => hl hv (hx.flag.mp hi)) (fun hi => hr hv hz (hy.flag.mp hi))
    · exact fun hv hi hj => hu hv hz (hx.flag.mp hi) (hy.flag.mp hj)
    · rintro rfl _
      exact decide_eq_true (radial hs.leading)

theorem free_retain (h : Stuck A F false) (hx : Contact A false i a)
    (ho : Order A d) (hs : Step A F true 0 m G)
    (hg : Stuck (child A true 0 m) G true) (hn : Lower (freeRank i a)) :
    False := by
  obtain ⟨k,p,hp,hk,_⟩ := advance hs ho
  obtain ⟨q,hq,he⟩ := retained_contact hs.leading hx
  obtain ⟨d',ho'⟩ := hg.order
  have hh := free_hard hx h.hard
  have hc := corner_hard hp hq ho' hg.hard
  apply (not_lt_of_ge (hn.2 hg hp hq))
  apply free_corner hh.1 hk he hc.2
  rintro rfl rfl rfl
  have hd : d = 1 := by cases k <;> simp [Fresh] at hk <;> omega
  subst d
  exact decide_eq_false (child_not_radial ho hx (hh.2 rfl))

/-- If rank persists, the new exponent drops, except possibly on a
transition from a non-invariant component to an invariant one. -/
theorem Stuck.free_step (h : Stuck A F false) (hx : Contact A false i a)
    (hn : Lower (freeRank i a)) :
    ∃ c m G k p, Step A F false c m G ∧ Stuck (child A false c m) G false ∧
      Contact (child A false c m) false k p ∧ freeRank k p = freeRank i a ∧
      (2 ≤ m ∨ i = false ∧ k = true ∧ m = 1) := by
  obtain ⟨d,ho⟩ := h.order
  obtain ⟨s,c,m,G,hc,hs,hg⟩ := h.next
  cases s
  · obtain ⟨k,p,hp,hk,hl,_⟩ := advance hs ho
    have ht := (free_hard hx h.hard).1
    have hu := free_free ht (hx.order ho) hk (fun hi hu => hl hu (hx.flag.mp hi))
    exact ⟨c,m,G,k,p,hs,hg,hp,hu.resolve_left (not_lt.mpr (hn.1 hg hp))⟩
  · obtain rfl := hc rfl
    exact (free_retain h hx ho hs hg hn).elim

end Plane.Foliate
