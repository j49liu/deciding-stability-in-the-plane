import Plane.CrossHyperbolic

/-! # Complexity lower bounds for hyperbolic circles -/
noncomputable section
namespace Plane.Cross
open Scalar Plane.ODE Plane.Radial Rates Index Set Real

/-- A circle is indexed by its squared radius. -/
def circles (A : ℝ → ℝ) := {s : ℝ | 0 < s ∧ Returns A (√s:ℂ)}

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H) (e : ℕ)

include h

theorem circle_iff (s : ℝ) : s ∈ circles (outside H e) ↔ H e s = 1 := by
  constructor
  · rintro ⟨hs,hr⟩
    have hn : (√s:ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hs).ne'
    rw [returns_iff (outside_smooth h e) (bounded_outside h e) hn,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt hs.le,outside_root h] at hr
    exact hr
  · intro hr
    have hs : 0 < s := by
      by_contra! he
      linarith [h.positive e s (by linarith)]
    have hn : (√s:ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hs).ne'
    refine ⟨hs,?_⟩
    rwa [returns_iff (outside_smooth h e) (bounded_outside h e) hn,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt hs.le,outside_root h]

theorem circles_finite :
    Set.Finite (circles (outside H e)) ↔ Set.Finite {n | U e n} := by
  constructor
  · intro hc
    by_contra! hi
    obtain ⟨R,hR⟩ := hc.bddAbove
    obtain ⟨s,hs,hz⟩ := large_zeros h e hi R
    exact hs.not_ge (hR ((circle_iff h e s).mpr hz))
  · intro hf
    obtain ⟨B,hb,hpair,_⟩ := h.roots
    have hp : ∀ n ∈ {n | U e n}, Set.Finite {t | B e n t} := by
      intro n hn
      obtain ⟨a,b,_,ht⟩ := hpair e n hn
      exact (Set.finite_singleton b |>.insert a).subset fun x hx => (ht x).mp hx
    apply (hf.biUnion hp).subset
    intro t ht
    obtain ⟨n,hn,hb⟩ := (hb _ _).mp ((circle_iff h e t).mp ht)
    exact mem_biUnion hn hb

theorem outside_complete (z : ℂ) :
    ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field (outside H e)) :=
  complete (outside_smooth h e) (bounded_outside h e) _

theorem inside_complete (σ : ℝ) (z : ℂ) :
    ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field (inside H e σ)) :=
  complete (inside_C1 h e σ) (bounded_inside h e σ) _

omit h

theorem zero_or_two (h : Classified Machine.First H) (n : ℕ) (hn : Machine.First e n) :
    ∃ a b, (n:ℝ) < a ∧ a < b ∧ circles (outside H e) = {a,b} := by
  obtain ⟨B,hb,hpair,_,hl⟩ := h.roots
  obtain ⟨a,b,hab,hB⟩ := hpair _ _ hn
  refine ⟨a,b,(max_lt_iff.mp (hl _ _ _ ((hB a).mpr (Or.inl rfl)))).2,hab,?_⟩
  ext t
  rw [circle_iff h,hb,Set.mem_insert_iff,Set.mem_singleton_iff,← hB]
  refine ⟨?_,fun ht => ⟨n,hn,ht⟩⟩
  rintro ⟨k,hk,ht⟩
  exact Machine.first_unique hk hn ▸ ht

theorem no_circles (h : Classified Machine.First H) (hn : ¬ Machine.Predicate e) :
    circles (outside H e) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro t ht
  have hh := h.high e (fun n h₀ => hn ((Machine.halts_iff_first e).mpr ⟨n,h₀⟩)) t
  linarith [(circle_iff h e t).mp ht]

theorem no_outer_bound (h : Classified Machine.First H) (b : ℕ → ℕ)
    (hb : Computable b) (hu : ∀ e s, s ∈ circles (outside H e) → s ≤ b e) : False := by
  apply Machine.no_first_bound b hb
  intro e n hn
  obtain ⟨a,c,h₁,_,he⟩ := zero_or_two e h _ hn
  have h₂ := hu e a (by simp [he])
  exact_mod_cast h₁.le.trans h₂

def CoEnumerable (P : ℕ → Prop) := REPred (fun i => ¬ P i)

theorem gas_complete (h : Classified Machine.First H) :
    Index.Complete CoEnumerable (fun e => Plane.ODE.GAS (field (outside H e))) := by
  have he (e : ℕ) : Plane.ODE.GAS (field (outside H e)) ↔ ¬ Machine.Predicate e := by
    rw [outside_gas h,Machine.halts_iff_first,not_exists]
  constructor
  · apply Machine.predicate_re.of_eq
    intro i
    simp only [he,not_not]
  · intro q hq
    obtain ⟨f,hf,heq⟩ := Machine.predicate_re_complete.2 hq
    refine ⟨f,hf,fun i => ?_⟩
    simpa only [he,not_not] using not_congr (heq i)

theorem universal_complete (h : Classified Universal.U H) :
    Index.Complete SigmaTwo (fun e => Set.Finite (circles (outside H e))) ∧
    Index.Complete PiTwo (fun e => Set.Infinite (circles (outside H e))) ∧
    Index.Complete PiTwo (fun e => Plane.ODE.LS (field (inside H e 1))) ∧
    Index.Complete SigmaTwo (fun e => Plane.ODE.LAS (field (inside H e (-1)))) := by
  have h₁ : (fun e => Set.Finite (circles (outside H e))) = FiniteSection :=
    funext fun e => propext (circles_finite h e)
  have h₂ : (fun e => Set.Infinite (circles (outside H e))) = fun e => ¬ FiniteSection e :=
    funext fun e => propext (not_congr (circles_finite h e))
  have h₃ : (fun e => Plane.ODE.LS (field (inside H e 1))) = fun e => ¬ FiniteSection e :=
    funext fun e => propext (inside_ls h e)
  have h₄ : (fun e => Plane.ODE.LAS (field (inside H e (-1)))) = FiniteSection :=
    funext fun e => propext (inside_las h e)
  rw [h₁,h₂,h₃,h₄]
  exact ⟨finite_complete,infinite_complete,infinite_complete,finite_complete⟩

theorem reductions :
    (∃ H, Classified Machine.First H) ∧ (∃ H, Classified Universal.U H) :=
  ⟨classified_exists Machine.first_enumerable,classified_exists Universal.enumerable⟩

end Plane.Cross
