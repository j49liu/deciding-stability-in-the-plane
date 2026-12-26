import Plane.SineSeriesBound
import Plane.SeriesOracleUniversal
import Plane.ScoreFamily

/-!
# Exact Taylor names for the planar sine language

Absolute mass at twice the requested radius bounds every finite subset
of the tail. If this mass is at most M, dropping terms of degree below
M+d leaves at most 2⁻ᵈ. The construction works also at radius zero.
-/
noncomputable section
namespace Plane.SineSeries
open Finset Euler.Net
open AlgebraicSeries (Index)

def packed (A B : Coeff) (p : Index) : Pt := ![A p,B p]

private theorem packed_code {A B : ℕ → Coeff} (ha : Rational A) (hb : Rational B) :
    ∃ c : ℕ × Index → ℕ, Primrec c ∧ ∀ q, pt (c q) = packed (A q.1) (B q.1) q.2 := by
  obtain ⟨u,hu,eu⟩ := ha
  obtain ⟨v,hv,ev⟩ := hb
  refine ⟨fun q => Encodable.encode (u q,v q),Primrec.encode.comp (hu.pair hv),?_⟩
  intro q
  funext i
  fin_cases i
  · simp only [Fin.zero_eta,pt_zero,unpack_encode,packed,Matrix.cons_val_zero]
    exact Complex.ofReal_injective (eu q)
  · simp only [Fin.mk_one,pt_one,unpack_encode,packed,Matrix.cons_val_one,Matrix.cons_val_zero]
    exact Complex.ofReal_injective (ev q)

private theorem radius_bound {A : Coeff} {b : ℕ} {f : Pt → ℝ} {R : ℕ}
    (h : ∀ x : Pt, ‖x‖ ≤ (R:ℝ) → Fits x A (f x) b) (s : Finset Index) :
    ∑ p ∈ s, (R:ℝ)^(p.1+p.2) * |A p| ≤ b := by
  have hs := h (fun _ => R) (by simp)
  have ht := (hs.value.summable.abs.sum_le_tsum s (fun _ _ => abs_nonneg _)).trans hs.bound
  simpa [term,abs_mul,abs_pow,pow_add] using ht

private theorem budget {G : Index → Pt} {R M : ℕ}
    (h : ∀ s : Finset Index, ∑ p ∈ s, ((2*R:ℕ):ℝ)^(p.1+p.2) * ‖G p‖ ≤ M) (d : ℕ) :
    Series.AbsoluteTail G R d (M+d) := by
  intro s hs
  have hm : (M:ℝ) ≤ 2^M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
  rw [le_div_iff₀ (by positivity),← mul_le_mul_iff_right₀ (show (0:ℝ) < 2^M by positivity),
    mul_one,mul_comm _ ((2:ℝ)^d),← mul_assoc,← pow_add,mul_sum]
  refine (sum_le_sum ?_).trans ((h s).trans hm)
  intro p hp
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (hs p hp)) (by positivity)) (by positivity)

theorem program {F : ℕ → Pt → Pt}
    (h₀ : BoundedSeries (fun e z => F e z 0)) (h₁ : BoundedSeries (fun e z => F e z 1)) :
    ∃ p : Series.Taylor, ∀ e, ∃ A, Series.ExactName p e A (F e) := by
  obtain ⟨A,B,hA,hB,h⟩ := h₀
  obtain ⟨C,D,hC,hD,h'⟩ := h₁
  obtain ⟨c,hc,he⟩ := packed_code hA hC
  let bound (q : ℕ × ℕ × ℕ) := B (q.1,2*q.2.1) + D (q.1,2*q.2.1) + q.2.2
  have hb : Primrec bound := by
    have hq : Primrec (fun q : ℕ × ℕ × ℕ => (q.1,2*q.2.1)) :=
      Primrec.fst.pair (Primrec.nat_mul.comp (.const _) (Primrec.fst.comp .snd))
    exact Primrec.nat_add.comp (Primrec.nat_add.comp (hB.comp hq) (hD.comp hq))
      (Primrec.snd.comp .snd)
  refine ⟨Series.of_functions hc hb,fun e => ⟨packed (A e) (C e),?_⟩⟩
  constructor
  · intro x
    obtain ⟨R,hR⟩ := exists_nat_gt ‖x‖
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa only [HasSum,term,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fin.zero_eta,packed,
        Matrix.cons_val_zero] using! (h e R x hR.le).value
    · simpa only [HasSum,term,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fin.mk_one,packed,
        Matrix.cons_val_one,Matrix.cons_val_zero] using! (h' e R x hR.le).value
  · exact fun _ _ => ⟨_,rfl⟩
  · rintro i j _ rfl
    exact he (e,i,j)
  · exact fun _ _ _ => ⟨_,rfl⟩
  · rintro R d _ _ rfl
    apply budget (M := B (e,2*R) + D (e,2*R))
    intro s
    rw [Nat.cast_add]
    refine le_trans ?_ (add_le_add (radius_bound (h e (2*R)) s) (radius_bound (h' e (2*R)) s))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [norm_point,packed,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

end Plane.SineSeries

namespace Plane.Euler.Net.Series

theorem sine_names {F : ℕ → Pt → Pt} (h : ∀ i, Sine (fun e z => F e z i)) :
    ∃ p : Taylor, ∀ e, ∃ A, ExactName p e A (F e) :=
  SineSeries.program (SineSeries.arithmetic (h 0)) (SineSeries.arithmetic (h 1))

theorem sine_codes {F : ℕ → Pt → Pt} (h : ∀ i, Sine (fun e z => F e z i))
    (hz : ∀ e, F e 0 = 0) : ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, Accepts (g e) (F e) := by
  obtain ⟨p,hp⟩ := sine_names h
  obtain ⟨g,hg,he⟩ := recode p
  refine ⟨g,hg,fun e => ⟨hz e,?_⟩⟩
  obtain ⟨A,hA⟩ := hp e
  exact ⟨A,he _ _ _ hA⟩

theorem escape_codes :
    ∃ H M, Escape.EscapeFamily H M ∧ ∃ g : ℕ → ℕ, Primrec g ∧
      ∀ e, Accepts (g e) (Escape.field M H e) ∧ (Stable (g e) ↔ Index.Total e) := by
  obtain ⟨H,M,h⟩ := Escape.escape_theorem
  obtain ⟨g,hg,he⟩ := sine_codes h.formula (fun e => (h.unique_zero e 0).mpr rfl)
  exact ⟨H,M,h,g,hg,fun e => ⟨he e,(he e).stable.trans (h.gas e)⟩⟩

end Plane.Euler.Net.Series
