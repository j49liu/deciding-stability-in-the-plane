import Plane.AdaptRefine

/-! # Uniform depth of a resolution without positive rational ratios

Among terminal points, only singular points may require refinement.
The singular slopes lie in a finite set even on a transverse divisor.
-/

noncomputable section
namespace Plane.Foliate
open Euler.Net BlowupJet Filter Topology
open Resolve (Jet Expansion)

variable {A : Jet} {F : Pt → Pt} {b : Bool} {n : ℕ}
  {m : Bool → ℝ → ℕ} {G : Bool → ℝ → Pt → Pt} {B : Bool → ℝ → Bool}

theorem finite_unadapted (step : ∀ s c, Step A F s c (m s c) (G s c))
    (hb : ∀ t, t ≠ 0 → B false t = false) (s : Bool) :
    {c : ℝ | (s = true → c = 0) ∧ ¬Adapted (child A s c (m s c)) (B s c)}.Finite := by
  have h := (step s 0).leading
  apply ((finite_slopes step hb s).1.union h.singular_slopes.1).subset
  rintro c ⟨hc,ht⟩
  by_cases hu : Terminal (child A s c (m s c)) (B s c)
  · right
    have he : m s 0 = m s c := (h.new_center c).unique (step s c).leading
    change numerator s c A (m s 0,0) = 0
    rw [he]
    by_contra hn
    exact ht ⟨hu,fun hz => (hn (by simpa [child,divide] using hz)).elim⟩
  exact .inl ⟨hc,hu⟩

theorem Adapted.level (h : Adapted A b) (n : ℕ) : AdaptLevel n A F b := by
  cases n
  · exact h
  · exact Or.inl h

theorem adapt_uniform (step : ∀ s c, Step A F s c (m s c) (G s c))
    (hb : ∀ t, t ≠ 0 → B false t = false)
    (h : ∀ s c, (s = true → c = 0) →
      ∀ᶠ n in atTop, AdaptLevel n (child A s c (m s c)) (G s c) (B s c)) :
    ∀ᶠ n in atTop, ∀ s c, (s = true → c = 0) →
      AdaptLevel n (child A s c (m s c)) (G s c) (B s c) := by
  apply eventually_all.mpr
  intro s
  have he := (eventually_all_finite (finite_unadapted step hb s)
    (p := fun c n => AdaptLevel n (child A s c (m s c)) (G s c) (B s c))).mpr
      (fun c hc => h s c hc.1)
  filter_upwards [he] with n hn c hc
  by_cases ht : Adapted (child A s c (m s c)) (B s c)
  · exact ht.level n
  exact hn c ⟨hc,ht⟩

theorem Refined.bound (h : Refined A F b) : ∀ᶠ n in atTop, AdaptLevel n A F b := by
  induction h with
  | stop ht => exact Eventually.of_forall fun n => ht.level n
  | @split A F b m G step _ ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (adapt_uniform (B := old b) step (by intro t ht; simp [old,ht]) ih)
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    cases n with
    | zero => omega
    | succ n => exact Or.inr ⟨m,G,step,hN n (by omega)⟩

theorem Refined.level (h : Refined A F b) : ∃ n, AdaptLevel n A F b := h.bound.exists

theorem AdaptLevel.refined (h : AdaptLevel n A F b) : Refined A F b := by
  induction n generalizing A F b with
  | zero => exact .stop h
  | succ n ih =>
    rw [AdaptLevel] at h
    rcases h with ht|⟨m,G,step,hs⟩
    · exact .stop ht
    exact .split m G step fun s c hc => ih (hs s c hc)

theorem adapt_first_level (step : ∀ s c, Step A F s c (m s c) (G s c))
    (h : ∀ s c, (s = true → c = 0) →
      Refined (child A s c (m s c)) (G s c) false) :
    ∃ n, ∀ s c, (s = true → c = 0) →
      AdaptLevel n (child A s c (m s c)) (G s c) false :=
  (adapt_uniform (B := fun _ _ => false) step (fun _ _ => rfl)
    (fun s c hc => (h s c hc).bound)).exists

theorem adapt_resolve (hf : Expansion A F) (ha : Alone F) :
    ∃ (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt) (n : ℕ),
      (∀ s c, Step A F s c (m s c) (G s c)) ∧
      ∀ s c, (s = true → c = 0) → AdaptLevel n (child A s c (m s c)) (G s c) false := by
  choose m G hg using steps hf ha
  obtain ⟨n,hn⟩ := adapt_first_level hg (fun s c _ =>
    adapted_reduction (hg s c).expansion ((hg s c).alone ha) false)
  exact ⟨m,G,n,hg,hn⟩

end Plane.Foliate
