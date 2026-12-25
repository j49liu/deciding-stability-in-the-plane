import Plane.RayOrder

/-! # Counting monotone pieces on a fixed positive vertical ray

The cells are indexed by the number of distinct real roots to the left
of, or at, a height. Empty cells are permitted. The partition uses no
algorithm for locating a root or a transition in basin membership.
-/
namespace Plane.Ray
open Set Polynomial Filter

def Pieces (P : ℝ → Prop) (d : ℕ) := ∃ J : Fin (d+1) → Set ℝ,
  (⋃ i, J i) = Ioi 0 ∧
  (∀ i, OrdConnected (J i)) ∧
  (∀ i j, i < j → ∀ x ∈ J i, ∀ y ∈ J j, x < y) ∧
  ∀ i, MonotoneOn P (J i) ∨ AntitoneOn P (J i)

noncomputable section
variable {F : ℂ → ℂ} {a : ℝ} {d : ℕ}

def before (p : ℝ[X]) (x : ℝ) := p.roots.toFinset.filter (· ≤ x)
def rank (p : ℝ[X]) (x : ℝ) := (before p x).card
def cell (p : ℝ[X]) (n : ℕ) := {x | 0 < x ∧ rank p x = n}

theorem before_mono (p : ℝ[X]) : Monotone (before p) := by
  intro x y h r hr
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨h₁,h₂.trans h⟩

theorem rank_mono (p : ℝ[X]) : Monotone (rank p) :=
  fun _ _ h => Finset.card_le_card (before_mono p h)

theorem rank_le (p : ℝ[X]) (x : ℝ) : rank p x ≤ p.natDegree :=
  (Finset.card_filter_le _ _).trans (p.roots.toFinset_card_le.trans p.card_roots')

theorem cell_connected (p : ℝ[X]) (n : ℕ) : OrdConnected (cell p n) := by
  refine ⟨fun x hx y hy z hz => ⟨hx.1.trans_le hz.1,?_⟩⟩
  exact le_antisymm ((rank_mono p hz.2).trans_eq hy.2)
    (hx.2.symm.trans_le (rank_mono p hz.1))

private theorem rank_jump {p : ℝ[X]} {x y : ℝ} (h : x ≤ y)
    (h₁ : p.eval x < 0 ∧ 0 < p.eval y ∨ 0 < p.eval x ∧ p.eval y < 0) :
    rank p x < rank p y := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h₁
  have hz : (0:ℝ) ∈ (fun t => p.eval t) '' Icc x y := by
    rcases h₁ with h₁|h₁
    · exact intermediate_value_Icc h p.continuous.continuousOn ⟨h₁.1.le,h₁.2.le⟩
    · exact intermediate_value_Icc' h p.continuous.continuousOn ⟨h₁.2.le,h₁.1.le⟩
  obtain ⟨t,ht,he⟩ := hz
  have ht' : t ∈ before p y := Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he),ht.2⟩
  refine Finset.card_lt_card ⟨before_mono p h,fun hle => ?_⟩
  have htx := le_antisymm (Finset.mem_filter.mp (hle ht')).2 ht.1
  subst t
  simp [he] at h₁

theorem cell_sign (p : ℝ[X]) (n : ℕ) :
    (∀ y ∈ cell p n, p.eval y ≤ 0) ∨ (∀ y ∈ cell p n, 0 ≤ p.eval y) := by
  by_contra! h
  obtain ⟨⟨y,hy,hpy⟩,⟨x,hx,hpx⟩⟩ := h
  rcases le_total x y with h|h
  · exact (rank_jump h (.inl ⟨hpx,hpy⟩)).ne (hx.2.trans hy.2.symm)
  · exact (rank_jump h (.inr ⟨hpy,hpx⟩)).ne (hy.2.trans hx.2.symm)

theorem Data.degree_bound (h : Data F) (hs : ODE.LAS F) (ha : 0 < a)
    (p : ℝ[X]) (hp : p.natDegree ≤ d) (he : ∀ y : ℝ, (F ⟨a,y⟩).re = p.eval y) :
    Pieces (member F a) d := by
  refine ⟨fun i => cell p i,?_,fun _ => cell_connected _ _,?_,?_⟩
  · ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨_,hx⟩ => hx.1,fun hx =>
      ⟨⟨rank p x,Nat.lt_succ_of_le ((rank_le p x).trans hp)⟩,hx,rfl⟩⟩
  · intro i j hij x hx y hy
    by_contra! hxy
    have hh : j.val ≤ i.val := hy.2.symm.trans_le ((rank_mono p hxy).trans_eq hx.2)
    exact hij.not_ge hh
  · intro i
    apply h.vertical_interval hs ha (fun _ hx => hx.1) (cell_connected p i)
    simpa only [he] using cell_sign p i

end
end Plane.Ray
