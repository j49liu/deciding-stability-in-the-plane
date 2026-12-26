import Plane.ChainIdeal
import Mathlib.RingTheory.Polynomial.Basic

/-! # Finite generation for polynomial expressions in a Noetherian chain -/
noncomputable section
namespace Plane.Chain
open Isolates.Level

theorem times_value (v : ℕ → ℝ) (p q : Poly) :
    value v (times p q) = value v p * value v q := by
  have hw (w : Word) : value v (q.map (w ++ ·)) = word v w * value v q := by
    induction q with
    | nil => simp [value]
    | cons u q ih => rw [List.map_cons, value_cons, word_append, ih, value_cons, mul_add]
  unfold times
  induction p with
  | nil => simp [value]
  | cons w p ih => rw [List.flatMap_cons, value_append, hw, ih, value_cons, add_mul]

private abbrev RingOf (e : ℕ) := MvPolynomial (Fin (get e).1.length) K

private def symbol (e i : ℕ) : RingOf e :=
  if h : i < (get e).1.length then MvPolynomial.X ⟨i,h⟩
  else MvPolynomial.C (lift (row e i).1)

private def form (e : ℕ) (p : Poly) : RingOf e :=
  (p.map fun w => (w.map (symbol e)).prod).sum

private def specialize (e : ℕ) (v : ℕ → ℝ) : RingOf e →+* ℝ :=
  MvPolynomial.eval₂Hom κ (fun i => v i.val)

private theorem specialize_symbol (e : ℕ) (v : ℕ → ℝ) (i : ℕ) :
    specialize e v (symbol e i) = env e v i := by
  by_cases h : i < (get e).1.length
  · simp [symbol, specialize, env, h, MvPolynomial.eval₂Hom_X']
  · simp [symbol, specialize, env, h, initial, κ, MvPolynomial.eval₂Hom]

private theorem specialize_form (e : ℕ) (v : ℕ → ℝ) (p : Poly) :
    specialize e v (form e p) = value (env e v) p := by
  simp only [form, value, map_list_sum, map_list_prod, List.map_map, Function.comp_def,
    specialize_symbol]
  rfl

private theorem symbol_tail (e n : ℕ) :
    symbol e (n + (get e).1.length) = MvPolynomial.C (lift n) := by
  have h : (get e).1.length ≤ n + (get e).1.length := Nat.le_add_left _ _
  simp [symbol, not_lt.mpr h, row]

private theorem form_onto (e : ℕ) : Function.Surjective (form e) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, rfl⟩ := lift_onto a
    exact ⟨[[n + (get e).1.length]], by simp [form, symbol_tail]⟩
  | add f g ih jh =>
    obtain ⟨p, rfl⟩ := ih
    obtain ⟨q, rfl⟩ := jh
    exact ⟨p ++ q, by simp [form]⟩
  | mul_X f i ih =>
    obtain ⟨p, rfl⟩ := ih
    refine ⟨p.map (i.val :: ·), ?_⟩
    have hi : symbol e i.val = MvPolynomial.X i := by simp [symbol, i.isLt]
    rw [mul_comm]
    induction p with
    | nil => simp [form]
    | cons w p ih =>
      simp only [form, List.map_cons, List.sum_cons, List.prod_cons, hi, mul_add] at *
      rw [ih]


private def family (e : ℕ) (B : List Poly) : Set (RingOf e) :=
  form e '' {p | p ∈ B}

private theorem family_cons (e : ℕ) (p : Poly) (B : List Poly) :
    family e (p :: B) = insert (form e p) (family e B) := by
  have h : {q | q ∈ p :: B} = insert p {q | q ∈ B} := by ext; simp
  rw [family, h, Set.image_insert_eq, family]

private theorem combination (e : ℕ) (B : List Poly) (f : RingOf e)
    (hf : f ∈ Submodule.span (RingOf e) (family e B)) :
    ∃ C : List Poly, ∀ v : ℕ → ℝ,
      specialize e v f = value (env e v) (combo B C) := by
  induction B generalizing f with
  | nil =>
    have hz : f = 0 := by simpa [family] using hf
    exact ⟨[], fun v => by simp [hz, combo, value]⟩
  | cons p B ih =>
    rw [family_cons, Submodule.mem_span_insert] at hf
    obtain ⟨a, z, hz, rfl⟩ := hf
    obtain ⟨q, rfl⟩ := form_onto e a
    obtain ⟨C, hC⟩ := ih z hz
    refine ⟨q :: C, fun v => ?_⟩
    have h : combo (p :: B) (q :: C) = times p q ++ combo B C := rfl
    rw [h, value_append, times_value, smul_eq_mul, map_add, map_mul, hC,
      specialize_form, specialize_form, mul_comm]

/-- Every family of word polynomials has a finite generating subfamily.
Any designated member can be retained at the head of the list. -/
theorem basis (e : ℕ) (Z : Poly → Prop) (p : Poly) (hp : Z p) :
    ∃ B : List Poly, p ∈ B ∧ (∀ q ∈ B, Z q) ∧ ∀ q, Z q → Span e B q := by
  classical
  let S : Set (RingOf e) := form e '' {q | Z q}
  have h := IsNoetherian.noetherian (Submodule.span (RingOf e) S)
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  have hrep (f : RingOf e) (hf : f ∈ s) : ∃ q, Z q ∧ form e q = f := hs hf
  choose! g hZ hg using hrep
  let B := p :: s.toList.map g
  refine ⟨B, List.mem_cons_self, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
    exact hZ f (Finset.mem_toList.mp hf)
  · intro q hq
    have hsub : (s : Set (RingOf e)) ⊆ family e B := by
      intro f hf
      refine ⟨g f, List.mem_cons_of_mem _ ?_, hg f hf⟩
      exact List.mem_map.mpr ⟨f,Finset.mem_toList.mpr hf,rfl⟩
    have hm : form e q ∈ Submodule.span (RingOf e) S := Submodule.subset_span ⟨q,hq,rfl⟩
    rw [he] at hm
    obtain ⟨C,hC⟩ := combination e B (form e q) (Submodule.span_mono hsub hm)
    exact ⟨C, fun v => (specialize_form e v q).symm.trans (hC v)⟩

end Plane.Chain
