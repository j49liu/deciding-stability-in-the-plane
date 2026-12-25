import Plane.Product
import Plane.Cofinite

/-! # Interpolating a universal enumerable relation
A stage codes a triple (parameter, label, first accepting time).
We replace the paper's nonzero weight by 1/t! so a single exponential
series bounds the sum on every ball. The enumeration is still one-to-one.
-/
namespace Plane.Interpolation
open Rates Universal Scalar

def node (e n : ℕ) := 2^e * (2*n+1)

theorem node_pos (e n : ℕ) : 0 < node e n := by unfold node; positivity

theorem node_inj {e n i k : ℕ} (h : node e n = node i k) : e = i ∧ n = k := by
  have hn {e n i k : ℕ} (h : node e n = node i k) : i ≤ e := by
    by_contra! hlt
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    unfold node at h
    rw [hj,pow_add,pow_succ,mul_assoc,mul_assoc] at h
    have := Nat.eq_of_mul_eq_mul_left (by positivity) h
    omega
  have he := le_antisymm (hn h.symm) (hn h)
  subst i
  exact ⟨rfl,by have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^e) h; omega⟩

structure Schedule (R : ℕ → ℕ → Prop) where
  test : ℕ → Prop
  pr : PrimrecPred test
  spec : ∀ e n, R e n ↔ ∃ k, test (Nat.pair e (Nat.pair n k))
  single : ∀ e n k j, test (Nat.pair e (Nat.pair n k)) →
    test (Nat.pair e (Nat.pair n j)) → k = j

theorem schedule {R : ℕ → ℕ → Prop} (hR : Enumerable R) : Nonempty (Schedule R) := by
  obtain ⟨T,ht,he,hu⟩ := first_entry hR
  refine ⟨fun t => T t.unpair.1 t.unpair.2.unpair.1 t.unpair.2.unpair.2,?_,?_,?_⟩
  · exact ht.comp ((Primrec.fst.comp .unpair).pair
      (Primrec.unpair.comp (Primrec.snd.comp .unpair)))
  · simpa using he
  · simpa using hu

noncomputable section
open scoped Classical
open Filter Topology Metric Set

def site (t : ℕ) := node t.unpair.1 t.unpair.2.unpair.1

def C (j : ℕ) := B (· ≠ j)

theorem card {i j : ℕ} (hi : 0 < i) : C j i = 0 ↔ i ≠ j := by
  rw [C,← Complex.ofReal_natCast,zero_iff _ (by exact_mod_cast hi)]
  constructor
  · rintro ⟨n,hn,h⟩
    rwa [show i = n+1 by exact_mod_cast h]
  · intro h
    exact ⟨i-1,by simpa [Nat.sub_add_cancel hi] using h,by exact_mod_cast (Nat.sub_add_cancel hi).symm⟩

variable {R : ℕ → ℕ → Prop} (w : Schedule R)

def term (t : ℕ) (z : ℂ) :=
  if w.test t then ((z^2)^t / (t.factorial:ℂ)) * z * C (site t) z else 0

def A (z : ℂ) := ∑' t, term w t z

theorem term_bound {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) (t : ℕ) :
    ‖term w t z‖ ≤ ((r^2)^t / (t.factorial:ℝ)) * r * cap r := by
  have hr := (norm_nonneg _).trans hz
  unfold term
  split
  · simp only [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    gcongr
    exact bounded _ hz
  · rw [norm_zero]; unfold cap; positivity

theorem series_entire : Differentiable ℂ (A w) := by
  intro z
  let r := ‖z‖+1
  have hr : z ∈ ball (0:ℂ) r := by simp [r]
  have ht (i : ℕ) : DifferentiableOn ℂ (term w i) (ball 0 r) := by
    have hc : Differentiable ℂ (C (site i)) := entire _
    unfold term
    by_cases hi : w.test i <;> simp only [hi,ite_true,ite_false] <;> fun_prop
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (((Real.summable_pow_div_factorial (r^2)).mul_right r).mul_right (cap r)) ht
      isOpen_ball (fun i y hy => term_bound w (by simpa using (mem_ball_zero_iff.mp hy).le) i)
    ).differentiableAt (isOpen_ball.mem_nhds hr)

theorem odd (z : ℂ) : A w (-z) = -A w z := by
  unfold A
  rw [← tsum_neg]
  exact tsum_congr (fun t => by by_cases h : w.test t <;> simp [h,term,C,even])

theorem zero_origin : A w 0 = 0 := by simp [A,term]

theorem at_node (e n : ℕ) : A w (node e n) ≠ 0 ↔ R e n := by
  have hu (t : ℕ) (ht : term w t (node e n) ≠ 0) :
      ∃ k, t = Nat.pair e (Nat.pair n k) ∧ w.test t := by
    have hw : w.test t := by by_contra h; simp [term,h] at ht
    have hn : node e n = site t := by
      by_contra h
      simp [term,(card (node_pos e n)).mpr h] at ht
    obtain ⟨h1,h2⟩ := node_inj hn
    exact ⟨t.unpair.2.unpair.2,by rw [h1,h2,Nat.pair_unpair,Nat.pair_unpair],hw⟩
  rw [w.spec]
  constructor
  · intro h
    by_contra hh
    apply h
    unfold A
    rw [← tsum_zero (α := ℂ) (β := ℕ)]
    apply tsum_congr
    intro t
    by_contra ht
    obtain ⟨k,rfl,hk⟩ := hu t ht
    exact hh ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    rw [A,tsum_eq_single (Nat.pair e (Nat.pair n k))]
    · have hc : C (node e n) (node e n) ≠ 0 := mt (card (node_pos e n)).mp (by simp)
      simp only [term,site,hk,ite_true,Nat.unpair_pair]
      have hp : (node e n:ℂ) ≠ 0 := by exact_mod_cast (node_pos e n).ne'
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (by exact pow_ne_zero _ (pow_ne_zero _ hp))
        (by exact_mod_cast (Nat.factorial_pos _).ne')) hp) hc
    · intro t ht
      by_contra h
      obtain ⟨j,rfl,hj⟩ := hu t h
      exact ht (by rw [w.single e n j k hj hk])

end
end Plane.Interpolation
