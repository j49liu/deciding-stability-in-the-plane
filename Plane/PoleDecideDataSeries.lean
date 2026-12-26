import Plane.PoleRaysUniversal
import Plane.AlgebraicSeriesGuessBound
import Plane.Exact

/-!
# Effective two-variable series on the open unit disk

The operations needed for the two pole charts are multiplication by
a monomial, finite summation and linear combination. Parameters of
all these operations may depend on the input code.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational.Data
open Euler.Net AlgebraicSeries Filter Topology Finset
open Focal.Exact (algebraicNames Known)

def R (z : Pt) := z 0 ^ 2 + z 1 ^ 2
def mon (z : Pt) (p : Index) := z 0 ^ p.1 * z 1 ^ p.2

def Rep {α : Type} [Primcodable α] (f : α → Pt → ℝ) : Prop :=
  ∃ A : α → Index → ℝ, algebraicNames.Known (fun x : α × Index => A x.1 x.2) ∧
    ∀ a z, R z < 1 → HasSum (fun p => mon z p * A a p) (f a z)

namespace Rep
variable {α β : Type} [Primcodable α] [Primcodable β] {f g : α → Pt → ℝ}

theorem comp (hf : Rep f) {u : β → α} (hu : Primrec u) :
    Rep (fun b => f (u b)) := by
  obtain ⟨A,hk,hs⟩ := hf
  exact ⟨fun b => A (u b),hk.comp ((hu.comp .fst).pair .snd),fun b => hs (u b)⟩

theorem add (hf : Rep f) (hg : Rep g) : Rep (fun a z => f a z + g a z) := by
  obtain ⟨A,hk,hs⟩ := hf
  obtain ⟨B,hl,ht⟩ := hg
  exact ⟨fun a p => A a p + B a p,hk.add hl,fun a z hz =>
    ((hs a z hz).add (ht a z hz)).congr_fun fun p => by simp [mul_add]⟩

theorem sub (hf : Rep f) (hg : Rep g) : Rep (fun a z => f a z - g a z) := by
  obtain ⟨A,hk,hs⟩ := hf
  obtain ⟨B,hl,ht⟩ := hg
  exact ⟨fun a p => A a p - B a p,hk.sub hl,fun a z hz =>
    ((hs a z hz).sub (ht a z hz)).congr_fun fun p => by simp [mul_sub]⟩

theorem mul (hf : Rep f) {c : α → ℝ} (hc : algebraicNames.Known c) :
    Rep (fun a z => c a * f a z) := by
  obtain ⟨A,hk,hs⟩ := hf
  exact ⟨fun a p => c a * A a p,(hc.comp .fst).mul hk,fun a z hz =>
    ((hs a z hz).mul_left _).congr_fun fun p => by ring⟩

theorem sum {f : α → ℕ → Pt → ℝ} {n : α → ℕ} (hn : Primrec n)
    (hf : Rep (fun x : α × ℕ => f x.1 x.2)) :
    Rep (fun a z => ∑ i ∈ range (n a), f a i z) := by
  obtain ⟨A,hk,hs⟩ := hf
  refine ⟨fun a p => ∑ i ∈ range (n a), A (a,i) p,?_,?_⟩
  · apply Known.sum (hn.comp .fst)
    exact hk.comp (((Primrec.fst.comp .fst).pair .snd).pair (Primrec.snd.comp .fst))
  intro a z hz
  simp only [mul_sum]
  exact hasSum_sum fun i _ => hs (a,i) z hz

theorem sum_Icc {f : α → ℕ → Pt → ℝ} {n : α → ℕ} (hn : Primrec n)
    (hf : Rep (fun x : α × ℕ => f x.1 x.2)) :
    Rep (fun a z => ∑ i ∈ Icc 1 (n a), f a i z) := by
  simp only [← Ico_succ_right_eq_Icc,Order.succ_eq_add_one,sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  exact sum hn (f := fun a i => f a (1+i))
    (hf.comp (Primrec.fst.pair (Primrec.nat_add.comp (.const 1) .snd)))

private def shift (i j : ℕ) (A : Index → ℝ) (p : Index) :=
  if i ≤ p.1 ∧ j ≤ p.2 then A (p.1-i,p.2-j) else 0

private theorem shift_sum (i j : ℕ) {A : Index → ℝ} {y : ℝ} {z : Pt}
    (h : HasSum (fun p => mon z p * A p) y) :
    HasSum (fun p => mon z p * shift i j A p) (z 0 ^ i * z 1 ^ j * y) := by
  let w (p : Index) := (p.1+i,p.2+j)
  have hi : Function.Injective w := by rintro ⟨u,v⟩ ⟨a,b⟩ he; simpa [w] using he
  have hz : ∀ p ∉ Set.range w, mon z p * shift i j A p = 0 := by
    rintro ⟨a,b⟩ hp
    have hn : ¬ (i ≤ a ∧ j ≤ b) := fun he =>
      hp ⟨(a-i,b-j),by simp [w,Nat.sub_add_cancel he.1,Nat.sub_add_cancel he.2]⟩
    simp [shift,hn]
  apply (hi.hasSum_iff hz).mp
  apply (h.mul_left _).congr_fun
  intro p
  simp [w,mon,shift,pow_add]
  ring

theorem monomial (hf : Rep f) {i j : α → ℕ} (hi : Primrec i) (hj : Primrec j) :
    Rep (fun a z => z 0 ^ i a * z 1 ^ j a * f a z) := by
  obtain ⟨A,hk,hs⟩ := hf
  refine ⟨fun a => shift (i a) (j a) (A a),?_,fun a z hz => shift_sum _ _ (hs a z hz)⟩
  have ha := Primrec.fst.comp (Primrec.snd (α := α) (β := Index))
  have hb := Primrec.snd.comp (Primrec.snd (α := α) (β := Index))
  have hu := hi.comp (Primrec.fst (α := α) (β := Index))
  have hv := hj.comp (Primrec.fst (α := α) (β := Index))
  exact Known.ite ((Primrec.nat_le.comp hu ha).and (Primrec.nat_le.comp hv hb))
    (hk.comp (Primrec.fst.pair ((Primrec.nat_sub.comp ha hu).pair
      (Primrec.nat_sub.comp hb hv)))) (Known.zero _)

theorem coord (hf : Rep f) (k : Fin 2) : Rep (fun a z => z k * f a z) := by
  fin_cases k
  · simpa using hf.monomial (.const 1) (.const 0)
  · simpa using hf.monomial (.const 0) (.const 1)

theorem radial (hf : Rep f) {n : α → ℕ} (hn : Primrec n) :
    Rep (fun a z => (R z)^(n a) * f a z) := by
  have h (a : α) (z : Pt) : (R z)^n a * f a z =
      ∑ i ∈ range (n a+1), ((n a).choose i : ℝ) *
        (z 0^(2*i) * z 1^(2*(n a-i)) * f a z) := by
    rw [R,add_pow,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← pow_mul,← pow_mul]
    ring
  simp only [h]
  apply sum (Primrec.succ.comp hn)
  have hd := hn.comp (Primrec.fst (α := α) (β := ℕ))
  exact ((hf.comp .fst).monomial (Primrec.nat_mul.comp (.const 2) .snd)
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hd .snd))).mul
      (Known.nat _ (Jet.choose.comp hd .snd))

end Rep
end Plane.Evolution.PolynomialChart.Rational.Data
