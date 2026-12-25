import Plane.JetProgram

/-! # From a scalar Taylor program to planar homogeneous blocks
The first component of the radial perturbation is x F(x²+y²).
Interchanging the coordinates gives the second. Rotation is a fixed
rational polynomial. Total degree 2k+1 is represented by block k.
-/
noncomputable section
namespace Plane.Binomial
open Jet Return.Tail Interpolation

def entry (f : Fn) (k i : ℕ) := coeff f k * (k.choose i:ℂ)
def term (f : Fn) (x y : ℂ) (k i : ℕ) :=
  entry f k i * x^(2*i+1) * y^(2*(k-i))

def block (f : Fn) (x y : ℂ) (k : ℕ) := ∑ i ∈ Finset.range (k+1), term f x y k i

theorem expansion (f : Fn) (x y : ℂ) (k : ℕ) :
    block f x y k = coeff f k * (x^2+y^2)^k * x := by
  rw [block,add_pow,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [term,entry,pow_add,pow_mul,pow_one]
  ring

theorem represents {f : Fn} (hf : Differentiable ℂ f) (x y : ℂ) :
    HasSum (block f x y) (f (x^2+y^2) * x) := by
  simpa only [funext (expansion f x y)] using (hasSum hf (x^2+y^2)).mul_right x

abbrev Query (α : Type) := α × ℕ × ℕ
def xy (f : Fn) (m n : ℕ) :=
  if m%2 = 1 ∧ n%2 = 0 then entry f (m/2+n/2) (m/2) else 0

theorem coefficient (f : Fn) {i k : ℕ} (h : i ≤ k) :
    xy f (2*i+1) (2*(k-i)) = entry f k i := by
  rw [xy,ite_eq_left (by omega)]
  rw [show (2*i+1)/2 + 2*(k-i)/2 = k by omega,show (2*i+1)/2 = i by omega]

variable {α : Type} [Primcodable α] {F : α → Fn}

theorem query (h : TaylorData F) :
    Exact (fun q : Query α => xy (F q.1) q.2.1 q.2.2) := by
  have hm : Primrec (fun q : Query α => q.2.1) := Primrec.fst.comp .snd
  have hn : Primrec (fun q : Query α => q.2.2) := Primrec.snd.comp .snd
  have hi := Primrec.nat_div.comp hm (.const 2)
  have hk := Primrec.nat_add.comp hi (Primrec.nat_div.comp hn (.const 2))
  exact Exact.branch (PrimrecPred.and
      (Primrec.eq.comp (Primrec.nat_mod.comp hm (.const 2)) (.const 1))
      (Primrec.eq.comp (Primrec.nat_mod.comp hn (.const 2)) (.const 0)))
    ((h.exactCoeff.comp (Primrec.fst.pair hk)).mul (Exact.nat (Jet.choose.comp hk hi))) Exact.zero

theorem block_abs (f : Fn) (x y : ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), ‖term f x y k i‖ =
      ‖coeff f k * ((‖x‖^2+‖y‖^2:ℝ):ℂ)^k‖ * ‖x‖ := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    add_pow,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [term,entry,norm_mul,norm_pow,Complex.norm_natCast,pow_add,pow_mul,pow_one]
  ring

def Tail (f : Fn) (R p N : ℕ) := ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R →
  Summable (fun k => ∑ i ∈ Finset.range (k+N+1), ‖term f x y (k+N) i‖) ∧
  (∑' k, ∑ i ∈ Finset.range (k+N+1), ‖term f x y (k+N) i‖) ≤ 1/(2:ℝ)^p

theorem tail (h : TaylorData F) : ∃ b : Query α → ℕ, Primrec b ∧
    ∀ a R p N, b (a,R,p) ≤ N → Tail (F a) R p N := by
  obtain ⟨b,hb,ht⟩ := h.tail
  let d (q : Query α) := b (q.1,2*(q.2.1*q.2.1),q.2.2+q.2.1)
  have hr : Primrec (fun q : Query α => q.2.1) := Primrec.fst.comp .snd
  refine ⟨d,hb.comp (Primrec.fst.pair ((Primrec.nat_mul.comp (.const 2)
    (Primrec.nat_mul.comp hr hr)).pair (Primrec.nat_add.comp
      (Primrec.snd.comp .snd) hr))),?_⟩
  intro a R p N hn x y hx hy
  have hs : ‖((‖x‖^2+‖y‖^2:ℝ):ℂ)‖ ≤ ((2*(R*R):ℕ):ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    push_cast
    nlinarith [norm_nonneg x,norm_nonneg y]
  obtain ⟨hu,hv,_⟩ := ht a _ _ _ hn _ hs
  simp only [block_abs]
  refine ⟨hu.mul_right _,?_⟩
  rw [tsum_mul_right]
  have hm : (R:ℝ) ≤ 2^R := by exact_mod_cast (Nat.lt_two_pow_self (n := R)).le
  refine (mul_le_mul hv (hx.trans hm) (norm_nonneg _) (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by field_simp)

end Plane.Binomial
