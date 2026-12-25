import Plane.ReturnRotation
import Plane.Search

/-! # From an exact focal recursion to the center oracle and back -/
namespace Plane.Return.Rotation
open Scalar Rates Search Classical

/-- Both local predicates are Turing equivalent to the center condition.
The parameterization is closed under reflected time reversal. -/
theorem oracle_equivalence {L A C : ℕ → Prop} {s : ℕ → ℕ}
    (hl : REPred (fun i => ¬L i)) (ha : REPred A) (hs : Computable s)
    (hac : ∀ i, A i → L i) (hc : ∀ i, C i ↔ L i ∧ ¬A i)
    (hlc : ∀ i, C i ↔ L i ∧ L (s i)) (hca : ∀ i, C i ↔ ¬A i ∧ ¬A (s i)) :
    Relative C A ∧ Relative C L ∧ Relative A C ∧ Relative L C := by
  have h₁ : Relative C A :=
    two_calls (C := fun _ => True) ⟨fun _ => isTrue trivial,Computable.const true⟩ hs
      (fun i => by simp [hca,not_or])
  have h₂ : Relative C L := by
    have h : Algorithm (fun _ : Unit => bit L) (fun _ i => (bit L i,bit L (s i))) :=
      Algorithm.query.pair (Algorithm.query.comp (.base hs))
    apply (h.map Primrec.nat_mul).of_eq
    intro _ i
    by_cases a : L i <;> by_cases b : L (s i) <;> simp [bit,hlc,a,b]
  have h₃ : Relative A C := by
    apply reject_oracle _ (fun i hi => ((hc i).mp hi).2)
    apply race ha hl
    intro i hi
    rw [hc] at hi
    exact ⟨Iff.rfl,not_congr ⟨fun h => of_not_not fun h' => hi ⟨h,h'⟩,hac i⟩⟩
  refine ⟨h₁,h₂,h₃,?_⟩
  have h₄ : Algorithm (fun _ : Unit => bit C) (fun _ i => (bit A i,bit C i)) :=
    Algorithm.pair h₃ Algorithm.query
  apply (h₄.map Primrec.nat_add).of_eq
  intro _ i
  by_cases h : A i
  · simp [bit,h,hac _ h,hc]
  · simp [bit,h,hc]

theorem finite_prefix {R : Type*} [CommRing R] [IsNoetherianRing R] (m : ℕ → R) :
    ∃ N : ℕ, ∀ v : R →+* ℝ, (∀ n < N, v (m n) = 0) → ∀ n, v (m n) = 0 := by
  have h := IsNoetherian.noetherian (Submodule.span R (Set.range m))
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  have hv (x : R) (hx : x ∈ (s : Set R)) : ∃ n, m n = x := hs hx
  choose! n hn using hv
  obtain ⟨B,hB⟩ := (s.finite_toSet.image n).bddAbove
  refine ⟨B+1,fun v hz j => RingHom.mem_ker.mp ?_⟩
  have hl : Submodule.span R (Set.range m) ≤ RingHom.ker v := by
    rw [he]
    apply Submodule.span_le.mpr
    intro x hx
    have hh : n x ≤ B := hB ⟨x,hx,rfl⟩
    exact RingHom.mem_ker.mpr (by simpa only [hn x hx] using hz (n x) (by omega))
  exact hl (Submodule.subset_span (Set.mem_range_self _))

/-- The finite cutoff concerns the first nonzero coefficient. Symbolic
means after a nonzero coefficient are unconstrained. -/
theorem symbolic_cutoff {R : Type*} [CommRing R] [IsNoetherianRing R] (m : ℕ → R) :
    ∃ N : ℕ, ∀ (v : R →+* ℝ) (p : Series),
      (∀ n, Prefix p n → (v (m n) = 0 ↔ p.coeff n = 0)) →
      (Prefix p N ↔ p = 0) := by
  obtain ⟨N,hN⟩ := finite_prefix m
  refine ⟨N,fun v p ht => ⟨fun h => ?_,?_⟩⟩
  · have hh := hN v (fun n hn =>
      (ht n (fun i hi => h i (hi.trans hn))).mpr (h _ hn))
    by_contra hp
    have hz : Prefix p p.order := fun _ hi =>
      FormalMultilinearSeries.coeff_eq_zero.mpr (p.apply_eq_zero_of_lt_order hi)
    exact (FormalMultilinearSeries.apply_order_ne_zero hp)
      (FormalMultilinearSeries.coeff_eq_zero.mp ((ht _ hz).mp (hh _)))
  · rintro rfl i _
    exact FormalMultilinearSeries.coeff_eq_zero.mpr rfl

end Plane.Return.Rotation
