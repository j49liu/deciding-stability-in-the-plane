import Plane.BlowupJet

/-!
# Leading rows and maximal exceptional factors

Every row of the pullback has slope degree at most the row index.
The adjugate raises this bound by one. A nonzero source row always
survives in the same or next row of the numerator.
-/
noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Finset

/-- The Boolean flag selects the numerator or the ordinary pullback. -/
def raw (a s : Bool) (c : ℝ) (A : Index → Pt) :=
  if a then numerator s c A else pull s c A

def AtLeast (m : ℕ) (A : Index → Pt) :=
  ∀ p : Index, p.1 + p.2 < m → A p = 0

def Leading (m : ℕ) (B : Index → Pt) :=
  Divisible m B ∧ ∃ j, B (m,j) ≠ 0

variable {a s : Bool} {c : ℝ} {A B : Index → Pt} {m n i j : ℕ}

theorem sign_ne (s : Bool) : sign s ≠ 0 := by cases s <;> norm_num [sign]

theorem source_degree (s : Bool) (h : i ≤ n) :
    (source s n i).1 + (source s n i).2 = n := by
  cases s <;> simp [source,h,Nat.sub_add_cancel]

theorem pull_degree (h : n < j) : pull s c A (n,j) = 0 := by
  apply sum_eq_zero
  intro i hi
  have ht : i < j := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) h
  simp [Nat.choose_eq_zero_of_lt ht]

theorem numerator_degree (h : n + 1 < j) : numerator s c A (n,j) = 0 := by
  have he : pull s c A (n,j) = 0 := pull_degree (by omega)
  have hu : pull s c A (n-1,j) = 0 := pull_degree (by omega)
  have hv : pull s c A (n,j-1) = 0 := pull_degree (by omega)
  funext l
  fin_cases l <;> simp [numerator,he,hu,hv]

theorem raw_degree (h : n + 1 < j) : raw a s c A (n,j) = 0 := by
  cases a
  · exact pull_degree (by omega)
  · exact numerator_degree h

theorem divide_degree (h : n + m + 1 < j) :
    divide m (raw a s c A) (n,j) = 0 := raw_degree h

theorem AtLeast.pull_divisible (h : AtLeast m A) : Divisible m (pull s c A) := by
  intro n j hn
  apply sum_eq_zero
  intro i hi
  rw [h _ ((source_degree _ (Nat.le_of_lt_succ (mem_range.mp hi))).trans_lt hn),smul_zero]

theorem AtLeast.numerator_divisible (h : AtLeast m A) : Divisible m (numerator s c A) := by
  intro n j hn
  have hp := h.pull_divisible (s := s) (c := c)
  funext l
  fin_cases l <;> simp [numerator,hp n j hn,hp (n-1) j (by omega),hp n (j-1) hn]

theorem AtLeast.divisible (h : AtLeast m A) : Divisible m (raw a s c A) := by
  cases a
  · exact h.pull_divisible
  · exact h.numerator_divisible

theorem Leading.unique (h : Leading m B) (k : Leading n B) : m = n := by
  obtain ⟨hm,j,hj⟩ := h
  obtain ⟨hn,i,hi⟩ := k
  exact le_antisymm (le_of_not_gt (fun he => hi (hm _ _ he)))
    (le_of_not_gt (fun he => hj (hn _ _ he)))

theorem Leading.divide (h : Leading m B) : ∃ j, BlowupJet.divide m B (0,j) ≠ 0 := by
  obtain ⟨j,hj⟩ := h.2
  exact ⟨j,by simpa [BlowupJet.divide] using hj⟩

theorem leading_exists (h : B ≠ 0) : ∃ m, Leading m B := by
  classical
  have he : ∃ n j, B (n,j) ≠ 0 := by
    by_contra! he
    exact h (funext fun p => he p.1 p.2)
  exact ⟨Nat.find he,fun i j hi => by_contra (fun hh => Nat.find_min he hi ⟨j,hh⟩),
    Nat.find_spec he⟩

theorem pull_row (s : Bool) (c : ℝ) {p : Index} (hp : A p ≠ 0) :
    ∃ j, pull s c A (p.1+p.2,j) ≠ 0 := by
  classical
  let n := p.1+p.2
  let S := (range (n+1)).filter (fun i => A (source s n i) ≠ 0)
  have hn : S.Nonempty := by
    cases s
    · exact ⟨p.2,mem_filter.mpr ⟨mem_range.mpr (by unfold n;omega),
        by simpa [source,n] using hp⟩⟩
    · exact ⟨p.1,mem_filter.mpr ⟨mem_range.mpr (by unfold n;omega),
        by simpa [source,n] using hp⟩⟩
  let j := S.max' hn
  obtain ⟨hj,hj'⟩ := mem_filter.mp (S.max'_mem hn)
  refine ⟨j,?_⟩
  change pull s c A (n,j) ≠ 0
  rw [pull,sum_eq_single_of_mem j hj]
  · simpa [j] using hj'
  intro i hi hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · simp [Nat.choose_eq_zero_of_lt hlt]
  have hz : A (source s n i) = 0 := by
    by_contra hb
    exact (not_le.mpr hgt) (S.le_max' i (mem_filter.mpr ⟨hi,hb⟩))
  rw [hz,smul_zero]

private theorem adj_detect (h : Divisible (n+2) (numerator s c A)) :
    ∀ j, pull s c A (n,j) = 0 := by
  have hf (j : ℕ) : pull s c A (n,j) (first s) = 0 := by
    have he := congrFun (h (n+1) j (by omega)) 0
    simpa [numerator,sign_ne] using he
  intro j
  have hs : pull s c A (n,j) (second s) = 0 := by
    have he := congrFun (h n j (by omega)) 1
    simpa [numerator,hf,sign_ne] using he
  funext i
  cases s <;> fin_cases i <;> first | exact hf _ | exact hs

theorem source_detect {p : Index} (hp : A p ≠ 0) :
    ¬Divisible (p.1+p.2+2) (raw a s c A) := by
  obtain ⟨j,hj⟩ := pull_row s c hp
  intro hh
  cases a
  · exact hj (hh _ _ (by omega))
  · exact hj (adj_detect hh j)

theorem raw_ne_zero (h : A ≠ 0) : raw a s c A ≠ 0 := by
  intro he
  apply h
  funext p
  change A p = 0
  by_contra hp
  apply source_detect (a := a) (s := s) (c := c) hp
  rw [he]
  exact fun _ _ _ => rfl

theorem order_bound (h : Leading m (raw a s c A)) {p : Index} (hp : A p ≠ 0) :
    m ≤ p.1+p.2+1 := by
  by_contra! hn
  exact source_detect (a := a) (s := s) (c := c) hp
    (fun i j hi => h.1 i j (by omega))

end Plane.BlowupJet
