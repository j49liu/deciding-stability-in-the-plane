import Plane.JetLimit

/-! # Computing the jets of the base and omitted-factor products -/
noncomputable section
namespace Plane.Interpolation
open Plane.Jet
open scoped Classical
variable {α : Type} [Primcodable α]

theorem product_data {S : α → ℕ → Prop} (hs : PrimrecRel S) :
    Known (fun a => B (S a)) := by
  have hd : Known (fun p : α × ℕ => D (S p.1) p.2) := by
    let b (p : α × ℕ) := 2*(p.2+1)
    have hb : Primrec b := Primrec.nat_mul.comp (.const _) (Primrec.succ.comp .snd)
    have hp : PrimrecPred (fun p : α × ℕ => S p.1 (p.2+1)) :=
      hs.comp .fst (Primrec.succ.comp .snd)
    have he : Exact (fun p : α × ℕ => (((p.2:ℂ)+1)⁻¹)^b p) :=
      ((Exact.nat .snd).add Exact.one).inv.pow hb
    have hk := Known.branch hp ((Known.mono hb).mul (Known.const he)).neg Known.zero
    unfold D
    simpa only [b,div_eq_mul_inv,mul_pow] using hk
  have hf := (Known.one.add hd).product
  refine ⟨fun a => entire _,?_⟩
  simp only [product_jet]
  exact hf.data.comp ((Primrec.fst.pair .snd).pair .snd)

theorem C_data : Known C := by
  apply product_data (S := fun a j => j ≠ a)
  exact PrimrecPred.not (Primrec.eq.comp .snd .fst)

theorem I_data : Known (fun _ : α => I) := by
  have hh : PrimrecPred (fun p : α × ℕ => p.2 % 2 = 1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const _)) (.const _)
  apply product_data (S := fun _ => Odd)
  exact hh.of_eq fun p => (Nat.odd_iff).symm

theorem power_two : Primrec (fun n : ℕ => 2 ^ n) := by
  have h : Primrec₂ (fun (_ : ℕ) (k : ℕ) => 2^k) := by
    apply (Primrec.nat_rec (f := fun _ : ℕ => (1:ℕ)) (.const _)
      (g := fun _ p => p.2 * 2)
      ((Primrec.nat_mul.comp (Primrec.snd.comp .snd) (.const 2)).to₂)).of_eq
    intro _ k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ,← ih]
  exact h.comp (.const 0) .id

theorem site_pr : Primrec site :=
  Primrec.nat_mul.comp (power_two.comp (Primrec.fst.comp .unpair))
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp .unpair)))))

variable {R : ℕ → ℕ → Prop} (w : Schedule R)

theorem term_data : Known (term w) := by
  have hw : Known fun t : ℕ => fun z : ℂ => z^(2*t) :=
    Known.mono (Primrec.nat_mul.comp (.const _) .id)
  have hz : Known fun _ : ℕ => fun z : ℂ => z := by
    simpa using Known.mono (α := ℕ) (.const 1)
  have hh := Known.branch w.pr (((hw.mul (Known.const
    (Exact.nat Taylor.factorial_pr).inv)).mul hz).mul (C_data.comp site_pr)) Known.zero
  unfold term
  simpa only [div_eq_mul_inv,pow_mul] using hh

end Plane.Interpolation
