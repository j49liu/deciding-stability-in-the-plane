import Plane.FoliateDescent
import Plane.FoliateFinite

/-!
# Finite real reduction for an isolated planar singularity

There is no need to complexify or to remove a possibly nontrivial
common complex factor. Except at the initial point, every chart
carries at least one exceptional axis. The input can also be regular.
-/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Resolve Filter Topology

variable {A : Jet} {F : Pt → Pt} {b i j : Bool} {a t d n : ℕ}

theorem Stuck.center (h : Stuck A F false) (hx : Contact A false i a)
    (hn : Lower (freeRank i a)) : F 0 = 0 := by
  obtain ⟨c,m,G,k,p,hs,_,_,_,hm⟩ := h.free_step hx hn
  obtain ⟨d,ho⟩ := h.order
  obtain ⟨u,v,_,hv,_⟩ := advance hs ho
  have hd : 0 < d := by cases u <;> simp [Fresh] at hv <;> omega
  exact h.expansion.center.trans (ho.low (0,0) hd)

def phase (i : Bool) (d : ℕ) := 2*d + if i then 0 else 1

theorem bounded_free (h : Stuck A F false) (hx : Contact A false i a)
    (hn : Lower (freeRank i a)) (hb : Bound F false d 0) (he : phase i d = n) :
    False := by
  induction n using Nat.strong_induction_on generalizing F A i a d with
  | h n ih =>
    have hd := hb.pos h.expansion.analytic.continuousAt (h.center hx hn)
    obtain ⟨c,m,G,k,p,hs,hg,hp,hr,hm⟩ := h.free_step hx hn
    have hl : phase k (d+1-m) < n := by
      cases i <;> cases k <;> simp [phase] at he hm ⊢ <;> omega
    rw [← hr] at hn
    exact ih _ hl hg hp hn (hs.bound hb) rfl

theorem not_free (h : Stuck A F false) (hx : Contact A false i a)
    (hn : Lower (freeRank i a)) : False := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h.alone
  have hi : Isolates.Isolated F := ⟨h.center hx hn,r,hr,fun z hz =>
    hh (by simpa using hz)⟩
  obtain ⟨N,l,hl,hg⟩ := Isolates.lojasiewicz F h.expansion.analytic hi
  exact bounded_free h hx hn (initial hl hg false) rfl

def Fails (n : ℕ) :=
  (∃ A F i a, Stuck A F false ∧ Contact A false i a ∧ freeRank i a = n) ∨
  ∃ A F i j a t, Stuck A F true ∧ Contact A false i a ∧ Contact A true j t ∧
    rank (special A) i j a t = n

theorem reduction (hf : Expansion A F) (ha : Alone F) (b : Bool) : Reduced A F b := by
  classical
  by_contra hh
  have hw : ∃ n, Fails n := by
    obtain ⟨i,a,hx⟩ := ha.contact hf false
    cases b
    · exact ⟨_,.inl ⟨_,_,_,_,⟨hf,ha,hh⟩,hx,rfl⟩⟩
    obtain ⟨j,t,hy⟩ := ha.contact hf true
    exact ⟨_,.inr ⟨_,_,_,_,_,_,⟨hf,ha,hh⟩,hx,hy,rfl⟩⟩
  have hn : Lower (Nat.find hw) := by
    constructor
    · intro A F i a h hx
      exact Nat.find_min' hw (.inl ⟨_,_,_,_,h,hx,rfl⟩)
    · intro A F i j a t h hx hy
      exact Nat.find_min' hw (.inr ⟨_,_,_,_,_,_,h,hx,hy,rfl⟩)
  rcases Nat.find_spec hw with ⟨B,G,k,p,h,hx,he⟩|⟨B,G,k,l,p,q,h,hx,hy,he⟩
  · rw [← he] at hn
    exact not_free h hx hn
  · rw [← he] at hn
    exact not_corner h hx hy hn

/-- The first exceptional divisor is new in both charts. All
subsequent corners and free points are handled by the same recursion. -/
theorem resolve (hf : Expansion A F) (ha : Alone F) :
    ∃ (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt) (n : ℕ),
      (∀ s c, Step A F s c (m s c) (G s c)) ∧
      ∀ s c, (s = true → c = 0) → Level n (child A s c (m s c)) (G s c) false := by
  choose m G hg using steps hf ha
  obtain ⟨n,hn⟩ := first_level hg (fun s c _ =>
    reduction (hg s c).expansion ((hg s c).alone ha) false)
  exact ⟨m,G,n,hg,hn⟩

end Plane.Foliate
