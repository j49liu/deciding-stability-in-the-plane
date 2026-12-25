import Plane.SeriesOracleExact
import Plane.Binomial

/-!
# Reindexing homogeneous blocks by the two exponents

Each block of degree 2k+1 has k+1 terms. The indexing map below
discards the first N blocks. We use absolute summability before
passing between block and multi-index sums.
-/

noncomputable section
namespace Plane.Euler.Net.Series
open Plane.Jet Plane.Binomial Finset

abbrev Pair := ℕ × ℕ
abbrev Slots (N : ℕ) := Σ k : ℕ, Fin (k+N+1)
def slot (N : ℕ) (p : Slots N) : Pair := (2*p.2.val+1,2*(p.1+N-p.2.val))

theorem slot_inj (N : ℕ) : Function.Injective (slot N) := by
  rintro ⟨m,i⟩ ⟨n,j⟩ h
  simp only [slot,Prod.mk.injEq] at h
  have he : m = n := by omega
  subst n
  rw [show i = j from Fin.ext (by omega)]

def atom (f : Fn) (x y : ℂ) (p : Pair) := xy f p.1 p.2 * x^p.1 * y^p.2

theorem atom_slot (f : Fn) (x y : ℂ) (N : ℕ) (p : Slots N) :
    atom f x y (slot N p) = Binomial.term f x y (p.1+N) p.2.val := by
  rw [atom,slot,coefficient f (i := p.2.val) (k := p.1+N) (by omega)]
  rfl

theorem atom_zero (f : Fn) (x y : ℂ) (N : ℕ) (p : Pair) (hd : 2*N ≤ p.1+p.2)
    (hn : p ∉ Set.range (slot N)) : atom f x y p = 0 := by
  have he : ¬(p.1%2 = 1 ∧ p.2%2 = 0) := by
    intro hp
    refine hn ⟨⟨p.1/2+p.2/2-N,⟨p.1/2,by omega⟩⟩,?_⟩
    apply Prod.ext <;> simp only [slot] <;> omega
  simp only [atom,xy,ite_eq_right he,zero_mul]

def mass (f : Fn) (x y : ℂ) (k : ℕ) :=
  ∑ i ∈ range (k+1), ‖Binomial.term f x y k i‖

theorem slots_sum (f : Fn) (x y : ℂ) (N : ℕ)
    (h : Summable (fun k => mass f x y (k+N))) :
    HasSum (fun i : Slots N => ‖atom f x y (slot N i)‖) (∑' k, mass f x y (k+N)) := by
  have hb (k : ℕ) : HasSum (fun i : Fin (k+N+1) => ‖atom f x y (slot N ⟨k,i⟩)‖)
      (mass f x y (k+N)) := by
    simp only [atom_slot,mass]
    rw [← Fin.sum_univ_eq_sum_range]
    exact hasSum_fintype _
  apply h.hasSum.sigma_of_hasSum hb
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  exact ⟨fun k => (hb k).summable,h.congr fun k => (hb k).tsum_eq.symm⟩

theorem hasSum_atom {f : Fn} (hf : Differentiable ℂ f)
    (ht : ∀ R, ∃ N, Binomial.Tail f R 1 N) (x y : ℂ) :
    HasSum (atom f x y) (f (x^2+y^2)*x) := by
  obtain ⟨R,hr⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
  obtain ⟨N,hn⟩ := ht R
  have hs : Summable (mass f x y) := (summable_nat_add_iff N).mp
    (hn x y (le_max_left .. |>.trans hr.le) (le_max_right .. |>.trans hr.le)).1
  apply ((slot_inj 0).hasSum_iff (fun p hp => atom_zero f x y 0 p (by simp) hp)).mp
  refine (Binomial.represents hf x y).sigma_of_hasSum ?_ (slots_sum f x y 0 hs).summable.of_norm
  intro k
  simp only [Function.comp_apply,atom_slot,block]
  rw [← Fin.sum_univ_eq_sum_range]
  exact hasSum_fintype _

theorem atom_tail {f : Fn} {R d N : ℕ} (ht : Binomial.Tail f R d N)
    (s : Finset Pair) (hd : ∀ p ∈ s, 2*N ≤ p.1+p.2) :
    ∑ p ∈ s, (R:ℝ)^(p.1+p.2)*|(xy f p.1 p.2).re| ≤ (1:ℝ)/2^d := by
  let g (p : Pair) := if 2*N ≤ p.1+p.2 then ‖atom f R R p‖ else 0
  obtain ⟨hs,hb⟩ := ht R R (by simp) (by simp)
  have hu : HasSum g (∑' k, mass f R R (k+N)) := by
    apply ((slot_inj N).hasSum_iff (f := g) ?_).mp
    · have he : g ∘ slot N = fun i => ‖atom f R R (slot N i)‖ := by
        funext i
        simp only [Function.comp_apply,g]
        rw [ite_eq_left (by simp only [slot]; omega)]
      rw [he]
      exact slots_sum f R R N hs
    · intro p hp
      unfold g
      split
      · rename_i h
        rw [atom_zero _ _ _ _ _ h hp,norm_zero]
      · rfl
  refine (sum_le_sum (g := g) ?_).trans
    ((hu.summable.sum_le_tsum _ (fun i _ => by unfold g; split <;> positivity)).trans
    (hu.tsum_eq.trans_le hb))
  intro p hp
  unfold g
  rw [ite_eq_left (hd p hp),atom,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
  rw [pow_add,mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Complex.abs_re_le_norm _) (by positivity)) (by positivity)

end Plane.Euler.Net.Series
