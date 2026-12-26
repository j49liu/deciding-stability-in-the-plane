import Plane.PoleDecideDataSeries

/-!
# The rescaling factor at either pole

Expand (1 + r)⁻ᵈ in r = x² + y². The finite binomial sum inside
each row preserves the absolute sum, so regrouping by two exponents
is valid on the whole open unit disk.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational.Data
open Euler.Net AlgebraicSeries Filter Topology Finset
open Focal.Exact (algebraicNames Known)

private def weight (d n : ℕ) : ℝ :=
  if d = 0 then (if n = 0 then 1 else 0)
  else ((n+(d-1)).choose (d-1) : ℝ) * (-1)^n

private theorem weight_sum (d : ℕ) {z : Pt} (hz : R z < 1) :
    HasSum (fun n => weight d n * (R z)^n) (((1+R z)^d)⁻¹) := by
  cases d with
  | zero =>
    rw [pow_zero,inv_one]
    apply (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun
    intro n
    by_cases hn : n = 0 <;> simp [weight,hn]
  | succ d =>
    have hr : 0 ≤ R z := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hm : ‖-R z‖ < 1 := by simpa [Real.norm_of_nonneg hr]
    have h := hasSum_choose_mul_geometric_of_norm_lt_one d hm
    rw [sub_neg_eq_add,one_div] at h
    apply h.congr_fun
    intro n
    simp only [weight,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [show (-R z)^n = (-1)^n * R z ^ n by rw [← mul_pow,neg_one_mul],mul_assoc]

private def row (d : ℕ) (z : Pt) (p : Index) :=
  weight d (p.1+p.2) * ((p.1+p.2).choose p.1:ℝ) *
    (z 0 ^ 2)^p.1 * (z 1 ^ 2)^p.2

private theorem row_sum (d : ℕ) (z : Pt) (n : ℕ) :
    ∑' i : Fin (n+1), row d z (pair ⟨n,i⟩) = weight d n * R z ^ n := by
  rw [tsum_fintype,R,add_pow,mul_sum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [row,pair_apply,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  ring

private theorem row_abs (d : ℕ) (z : Pt) (n : ℕ) :
    ∑' i : Fin (n+1), ‖row d z (pair ⟨n,i⟩)‖ = ‖weight d n * R z ^ n‖ := by
  have hr : 0 ≤ R z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hr n),tsum_fintype,R,add_pow,mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [row,pair_apply,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),norm_mul]
  simp only [Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) _),Real.norm_natCast]
  ring

private theorem total (d : ℕ) {z : Pt} (hz : R z < 1) :
    HasSum (row d z) (((1+R z)^d)⁻¹) := by
  rw [← pair.hasSum_iff]
  have hs := weight_sum d hz
  have hi : Summable (row d z ∘ pair) := by
    apply summable_norm_iff.mp
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    exact hs.summable.norm.congr fun n => (row_abs d z n).symm
  rw [← hs.tsum_eq,← show ∑' p, (row d z ∘ pair) p = ∑' n, weight d n * R z^n by
    rw [hi.tsum_sigma]
    exact tsum_congr fun n => row_sum d z n]
  exact hi.hasSum

private def coeffSpeed (d : ℕ) (p : Index) :=
  if p.1%2 = 0 ∧ p.2%2 = 0 then
    weight d (p.1/2+p.2/2) * ((p.1/2+p.2/2).choose (p.1/2):ℝ)
  else 0

private theorem speed_sum (d : ℕ) (z : Pt) (hz : R z < 1) :
    HasSum (fun p => mon z p * coeffSpeed d p) (((1+R z)^d)⁻¹) := by
  let w (p : Index) : Index := (2*p.1,2*p.2)
  have hi : Function.Injective w := by rintro ⟨i,j⟩ ⟨a,b⟩ he;simpa [w] using he
  have hh : ∀ p ∉ Set.range w, mon z p * coeffSpeed d p = 0 := by
    rintro ⟨a,b⟩ hp
    have hn : ¬ (a%2=0 ∧ b%2=0) := by
      intro ht
      exact hp ⟨(a/2,b/2),Prod.ext (by simp [w];omega) (by simp [w];omega)⟩
    simp [coeffSpeed,hn]
  apply (hi.hasSum_iff hh).mp
  apply (total d hz).congr_fun
  intro p
  simp [row,mon,w,coeffSpeed,pow_mul]
  ring

private theorem weight_known {α : Type} [Primcodable α] {d n : α → ℕ}
    (hd : Primrec d) (hn : Primrec n) : algebraicNames.Known (fun i => weight (d i) (n i)) := by
  have ht := Primrec.nat_sub.comp hd (.const 1)
  exact Known.ite (Primrec.eq.comp hd (.const 0))
    (Known.ite (Primrec.eq.comp hn (.const 0)) (Known.one _) (Known.zero _))
    ((Known.nat _ (Jet.choose.comp (Primrec.nat_add.comp hn ht) ht)).mul
      ((Known.one _).neg.pow hn))

theorem Rep.speed {α : Type} [Primcodable α] {d : α → ℕ} (hd : Primrec d) :
    Rep (fun a z => ((1+R z)^(d a))⁻¹) := by
  refine ⟨fun a => coeffSpeed (d a),?_,fun a => speed_sum _⟩
  have hi := Primrec.fst.comp (Primrec.snd (α := α) (β := Index))
  have hj := Primrec.snd.comp (Primrec.snd (α := α) (β := Index))
  have hu := Primrec.nat_div.comp hi (.const 2)
  have hn := Primrec.nat_add.comp hu (Primrec.nat_div.comp hj (.const 2))
  exact Known.ite ((Primrec.eq.comp (Primrec.nat_mod.comp hi (.const 2)) (.const 0)).and
      (Primrec.eq.comp (Primrec.nat_mod.comp hj (.const 2)) (.const 0)))
    ((weight_known (hd.comp .fst) hn).mul (Known.nat _ (Jet.choose.comp hn hu)))
    (Known.zero _)

end Plane.Evolution.PolynomialChart.Rational.Data
