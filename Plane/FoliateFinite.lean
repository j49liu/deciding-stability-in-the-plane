import Plane.FoliateTree

/-!
# A common depth for all real directions

On an invariant exceptional component only singular points can force
a further split away from inherited corners. On a non-invariant
component only zeros of the normal polynomial can do so. The corner
can add at most the single direction of slope zero.
-/

noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Filter Topology
open Resolve (Jet)

variable {A : Jet} {F : Pt → Pt} {b s : Bool} {n k : ℕ} {c : ℝ}

/-- At a free point there are at most k+1 nonterminal directions. -/
theorem free_slopes (h : Leading k (numerator s c A)) :
    {t : ℝ | ¬ Terminal (child A s t k) false}.Finite ∧
      {t : ℝ | ¬ Terminal (child A s t k) false}.ncard ≤ k+1 := by
  have hn : A ≠ 0 := by
    intro he
    have hl : AtLeast (k+1) A := fun _ _ => by rw [he]; rfl
    obtain ⟨j,hj⟩ := h.2
    exact hj (hl.numerator_divisible k j (Nat.lt_succ_self k))
  obtain ⟨d,ho⟩ := Resolve.order_exists hn
  rcases h.branch ho with ⟨he,_⟩|⟨_,hf,hb⟩
  · obtain ⟨hf,hb⟩ := h.singular_slopes
    have hs : {t : ℝ | ¬ Terminal (child A s t k) false} ⊆
        {t : ℝ | numerator s t A (k,0) = 0} := by
      intro t ht
      by_contra hz
      exact ht (Or.inr ⟨(new_inv_iff (h.new_center t) ho).mpr he,.inl (by
        simpa [child,divide] using hz)⟩)
    exact ⟨hf.subset hs,(Set.ncard_le_ncard hs hf).trans hb⟩
  · have hs : {t : ℝ | ¬ Terminal (child A s t k) false} ⊆
        {t : ℝ | numerator s t A (k,0) 0 = 0} := by
      intro t ht
      by_contra hz
      exact ht (Or.inl (by simpa [child,divide] using hz))
    exact ⟨hf.subset hs,(Set.ncard_le_ncard hs hf).trans hb⟩

variable {m : Bool → ℝ → ℕ} {G : Bool → ℝ → Pt → Pt} {B : Bool → ℝ → Bool}

def nonterminal (A : Jet) (m : Bool → ℝ → ℕ) (B : Bool → ℝ → Bool) (s : Bool) :=
  {c : ℝ | (s = true → c = 0) ∧ ¬ Terminal (child A s c (m s c)) (B s c)}

theorem finite_slopes (step : ∀ s c, Step A F s c (m s c) (G s c))
    (hb : ∀ t, t ≠ 0 → B false t = false) (s : Bool) :
    (nonterminal A m B s).Finite ∧ (nonterminal A m B s).ncard ≤ m s 0 + 2 := by
  have h := (step s 0).leading
  obtain ⟨hf,hn⟩ := free_slopes h
  have hs : nonterminal A m B s ⊆
      insert 0 {t : ℝ | ¬ Terminal (child A s t (m s 0)) false} := by
    rintro t ⟨ht,hu⟩
    by_cases hz : t = 0
    · exact .inl hz
    have he : m s 0 = m s t := (h.new_center t).unique (step s t).leading
    cases s with
    | true => exact (hz (ht rfl)).elim
    | false =>
      rw [hb t hz,← he] at hu
      exact .inr hu
  refine ⟨(hf.insert 0).subset hs,?_⟩
  exact (Set.ncard_le_ncard hs (hf.insert 0)).trans
    ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ hn))

/-- The depth bounds the number of further blow-ups along any branch. -/
def Level : ℕ → Jet → (Pt → Pt) → Bool → Prop
  | 0 => fun A _ b => Terminal A b
  | n+1 => fun A F b => Terminal A b ∨
    ∃ (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt),
      (∀ s c, Step A F s c (m s c) (G s c)) ∧
      ∀ s c, (s = true → c = 0) →
        Level n (child A s c (m s c)) (G s c) (old b s c)

theorem Terminal.level (h : Terminal A b) (n : ℕ) : Level n A F b := by
  cases n
  · exact h
  · exact Or.inl h

theorem uniform (step : ∀ s c, Step A F s c (m s c) (G s c))
    (hb : ∀ t, t ≠ 0 → B false t = false)
    (h : ∀ s c, (s = true → c = 0) →
      ∀ᶠ n in atTop, Level n (child A s c (m s c)) (G s c) (B s c)) :
    ∀ᶠ n in atTop, ∀ s c, (s = true → c = 0) →
      Level n (child A s c (m s c)) (G s c) (B s c) := by
  apply eventually_all.mpr
  intro s
  have he : ∀ᶠ n in atTop, ∀ c ∈ nonterminal A m B s,
      Level n (child A s c (m s c)) (G s c) (B s c) := by
    apply (eventually_all_finite (finite_slopes step hb s).1).mpr
    exact fun c hc => h s c hc.1
  filter_upwards [he] with n hn c hc
  by_cases ht : Terminal (child A s c (m s c)) (B s c)
  · exact ht.level n
  · exact hn c ⟨hc,ht⟩

theorem Reduced.bound (h : Reduced A F b) : ∀ᶠ n in atTop, Level n A F b := by
  induction h with
  | stop ht => exact Eventually.of_forall fun n => ht.level n
  | @split A F b m G step _ ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (uniform (B := old b) step (by intro t ht; simp [old,ht]) ih)
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    cases n with
    | zero => omega
    | succ n => exact Or.inr ⟨m,G,step,hN n (by omega)⟩

theorem Reduced.level (h : Reduced A F b) : ∃ n, Level n A F b := h.bound.exists

theorem Level.reduced (h : Level n A F b) : Reduced A F b := by
  induction n generalizing A F b with
  | zero => exact .stop h
  | succ n ih =>
    rw [Level] at h
    rcases h with ht|⟨m,G,step,hs⟩
    · exact .stop ht
    exact .split m G step fun s c hc => ih (hs s c hc)

/-- The first blow-up has no pre-existing exceptional divisor. -/
theorem first_level (step : ∀ s c, Step A F s c (m s c) (G s c))
    (h : ∀ s c, (s = true → c = 0) →
      Reduced (child A s c (m s c)) (G s c) false) :
    ∃ n, ∀ s c, (s = true → c = 0) →
      Level n (child A s c (m s c)) (G s c) false :=
  (uniform (B := fun _ _ => false) step (fun _ _ => rfl)
    (fun s c hc => (h s c hc).bound)).exists

end Plane.Foliate
