import Plane.FocalAlgebraic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# A finite certificate for all real roots of a nonzero polynomial

Split over the complex numbers and take squared norms on the real
axis. The verification uses only real arithmetic on a fixed grid.
-/

noncomputable section
namespace Plane.BlowupRoots
open Focal.Alg Polynomial Finset

def test (m : ℕ) (f : ℝ → ℝ) (b : ℝ) (L : List (ℕ × ℕ)) :=
  L.length ≤ m ∧ b ≠ 0 ∧ ∀ n : ℕ, n < 2*m+1 →
    (f n)^2 = b^2 * (L.map (fun r => ((n:ℝ)-number r.1)^2+(number r.2)^2)).prod

private def factor (r : ℕ × ℕ) : ℝ[X] := (X - C (number r.1))^2 + C ((number r.2)^2)

private theorem product_degree (L : List (ℕ × ℕ)) :
    (L.map factor).prod.natDegree ≤ 2*L.length := by
  induction L with
  | nil => simp
  | cons r L ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons]
    have hr : (factor r).natDegree ≤ 2 := by
      unfold factor
      exact (natDegree_add_le ..).trans (by simp)
    exact natDegree_mul_le.trans (by omega)

theorem grid {p q : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (he : ∀ j : ℕ, j < n+1 → p.eval (j:ℝ) = q.eval (j:ℝ)) : p = q := by
  classical
  by_contra h
  let R := (p-q).roots
  have hs : (range (n+1)).image (fun j : ℕ => (j:ℝ)) ⊆ R.toFinset := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots (sub_ne_zero.mpr h)).mpr
      (by rw [IsRoot,eval_sub,he _ (mem_range.mp hj),sub_self]))
  have hh := (card_le_card hs).trans ((Multiset.toFinset_card_le R).trans
    ((card_roots' _).trans ((natDegree_sub_le ..).trans (max_le hp hq))))
  rw [card_image_of_injective _ Nat.cast_injective,card_range] at hh
  omega

variable {m : ℕ} {p : ℝ[X]} {b : ℝ} {L : List (ℕ × ℕ)}

theorem test.all (h : test m (fun x => p.eval x) b L) (hd : p.natDegree ≤ m) (x : ℝ) :
    (p.eval x)^2 = b^2 * (L.map (fun r => (x-number r.1)^2+(number r.2)^2)).prod := by
  obtain ⟨hl,_,he⟩ := h
  have hb : p^2 = C (b^2) * (L.map factor).prod := by
    apply grid (n := 2*m)
    · exact natDegree_pow_le.trans (by omega)
    · apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add]
      exact (product_degree _).trans (Nat.mul_le_mul_left 2 hl)
    intro j hj
    simpa [eval_list_prod,List.map_map,Function.comp_def,factor] using he j hj
  simpa [eval_list_prod,List.map_map,Function.comp_def,factor] using congrArg (eval x) hb

theorem test.roots (h : test m (fun x => p.eval x) b L) (hd : p.natDegree ≤ m) (x : ℝ) :
    p.eval x = 0 ↔ ∃ r ∈ L, x = number r.1 ∧ number r.2 = 0 := by
  rw [← sq_eq_zero_iff,h.all hd,mul_eq_zero,or_iff_right (pow_ne_zero 2 h.2.1),
    List.prod_eq_zero_iff,List.mem_map]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  constructor
  · intro e
    constructor
    · nlinarith [sq_nonneg (number r.2)]
    · nlinarith [sq_nonneg (x-number r.1)]
  rintro ⟨rfl,hz⟩
  simp [hz]

theorem algebraic_of_root {K : Type*} [Field K] [Algebra ℚ K] {q : K[X]} {z : K}
    (hq : q ≠ 0) (ha : ∀ j, IsAlgebraic ℚ (q.coeff j)) (hz : q.eval z = 0) :
    IsAlgebraic ℚ z := by
  have hm := monic_mul_leadingCoeff_inv hq
  have he : (q * C q.leadingCoeff⁻¹).eval z = 0 := by rw [eval_mul,hz,zero_mul]
  have hd : (q * C q.leadingCoeff⁻¹).natDegree ≠ 0 := by
    intro h
    rw [eq_one_of_monic_natDegree_zero hm h,eval_one] at he
    exact one_ne_zero he
  have hc (j : ℕ) : IsIntegral ℚ ((q * C q.leadingCoeff⁻¹).coeff j) := by
    rw [coeff_mul_C]
    exact ((ha j).mul (ha q.natDegree).inv).isIntegral
  exact (IsIntegral.of_aeval_monic_of_isIntegral_coeff hm hd
    (by rw [he];exact isIntegral_zero) hc).isAlgebraic

private theorem ofReal_iff (x : ℝ) : IsAlgebraic ℚ (x:ℂ) ↔ IsAlgebraic ℚ x :=
  isAlgebraic_algebraMap_iff (S := ℝ) (A := ℂ) Complex.ofReal_injective

private theorem real_part {z : ℂ} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ z.re := by
  have hc : IsAlgebraic ℚ (starRingEnd ℂ z) :=
    (h.isIntegral.map Complex.conjAe).isAlgebraic
  have he := h.add hc
  rw [Complex.add_conj,ofReal_iff] at he
  have ht : IsAlgebraic ℚ (2 : ℝ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num)) ht he

def decode (r : ℕ × ℕ) : ℂ := ⟨number r.1,number r.2⟩

private theorem encode_root {z : ℂ} (hz : IsAlgebraic ℚ z) : ∃ r, decode r = z := by
  have hi := real_part (hz.mul (Complex.isIntegral_I ℚ).isAlgebraic.neg)
  simp at hi
  obtain ⟨u,hu⟩ := (Focal.Exact.algebraic_range _).mpr (real_part hz)
  obtain ⟨v,hv⟩ := (Focal.Exact.algebraic_range _).mpr hi
  exact ⟨(u,v),Complex.ext hu hv⟩

/-- The full multiset of complex roots with both coordinates given by
real algebraic codes. Multiplicity is retained. -/
theorem root_list (hp : p ≠ 0) (ha : ∀ j, IsAlgebraic ℚ (p.coeff j)) :
    ∃ L : List (ℕ × ℕ), L.length = p.natDegree ∧
      (↑(L.map decode) : Multiset ℂ) = (p.map Complex.ofRealHom).roots := by
  let q := p.map Complex.ofRealHom
  have hq : q ≠ 0 := map_ne_zero hp
  have hc (j : ℕ) : IsAlgebraic ℚ (q.coeff j) := by
    rw [show q = p.map Complex.ofRealHom from rfl,coeff_map]
    exact (ofReal_iff _).mpr (ha j)
  have he (z : ℂ) : ∃ r, z ∈ q.roots → decode r = z := by
    by_cases hz : z ∈ q.roots
    · obtain ⟨r,hr⟩ := encode_root (algebraic_of_root hq hc ((mem_roots hq).mp hz))
      exact ⟨r,fun _ => hr⟩
    exact ⟨(0,0),fun h => (hz h).elim⟩
  choose f hf using he
  refine ⟨q.roots.toList.map f,?_,?_⟩
  · rw [List.length_map,Multiset.length_toList,← (IsAlgClosed.splits q).natDegree_eq_card_roots]
    exact natDegree_map _
  · have hh : (q.roots.toList.map f).map decode = q.roots.toList := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) fun z hz =>
        hf z (Multiset.mem_toList.mp hz)).trans (List.map_id _)
    rw [hh,Multiset.coe_toList]

theorem exists_test (hp : p ≠ 0) (hd : p.natDegree ≤ m)
    (ha : ∀ j, IsAlgebraic ℚ (p.coeff j)) :
    ∃ b L, test m (fun x => p.eval x) (number b) L := by
  obtain ⟨L,hL,he⟩ := root_list hp ha
  obtain ⟨b,hb⟩ := (Focal.Exact.algebraic_range p.leadingCoeff).mpr (ha p.natDegree)
  change number b = _ at hb
  refine ⟨b,L,hL.trans_le hd,by rw [hb];exact leadingCoeff_ne_zero.mpr hp,?_⟩
  intro n _
  have h := (IsAlgClosed.splits (p.map Complex.ofRealHom)).eval_eq_prod_roots
    (Complex.ofRealHom (n:ℝ))
  rw [eval_map_apply,leadingCoeff_map,← he,Multiset.map_coe,Multiset.prod_coe] at h
  have h' := congrArg Complex.normSq h
  rw [hb]
  rw [Complex.normSq_mul,map_list_prod] at h'
  simpa [List.map_map,Function.comp_def,Complex.normSq_apply,decode,pow_two] using h'

end Plane.BlowupRoots
