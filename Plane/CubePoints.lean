import Plane.NetUpper
import Plane.SeriesOracleFold

/-! # Exact rational points and norm comparisons in every finite dimension -/
noncomputable section
namespace Plane.Euler.Cube
open Scalar.Numeric

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Code (n : ℕ) := Fin n → QCode

def encode {n : ℕ} (p : Code n) := @Encodable.encode (Code n) Primcodable.toEncodable p

theorem encode_pr (n : ℕ) : Primrec (encode (n := n)) := Primrec.encode

def unpack (n i : ℕ) : Code n :=
  (@Encodable.decode (Code n) Primcodable.toEncodable i).getD (fun _ => natQ 0)

def pt (n i : ℕ) : V n := fun k => val (unpack n i k)

theorem unpack_pr (n : ℕ) : Primrec (unpack n) :=
  Primrec.option_getD.comp .decode (.const _)

@[simp] theorem unpack_encode {n : ℕ} (p : Code n) :
    unpack n (encode p) = p := by rw [unpack,encode,@Encodable.encodek (Code n) Primcodable.toEncodable p]; rfl

variable {n : ℕ} {α : Type} [Primcodable α]

theorem all_pr {P : α → Fin n → Prop} (h : ∀ i, PrimrecPred (fun a => P a i)) :
    PrimrecPred (fun a => ∀ i, P a i) := by
  induction n with
  | zero =>
    simp only [Fin.forall_fin_zero]
    exact (Primrec.eq.comp (Primrec.const (α := α) 0) (.const 0)).of_eq (fun _ => by simp)
  | succ n ih =>
    simp only [Fin.forall_fin_succ]
    exact (h 0).and (ih (P := fun a i => P a i.succ) (fun i => h i.succ))

theorem all_re {P : α → Fin n → Prop} (h : ∀ i, REPred (fun a => P a i)) :
    REPred (fun a => ∀ i, P a i) := by
  induction n with
  | zero =>
    simp only [Fin.forall_fin_zero]
    exact (Primrec.eq.comp (Primrec.const (α := α) 0) (.const 0)).computablePred.to_re.of_eq
      (fun _ => by simp)
  | succ n ih =>
    simp only [Fin.forall_fin_succ]
    exact both (h 0) (ih (P := fun a i => P a i.succ) (fun i => h i.succ))

theorem norm_lt_pr {v : α → Code n} {r : α → QCode} (hv : Primrec v) (hr : Primrec r) :
    PrimrecPred (fun a => ‖fun i => val (v a i)‖ < val (r a)) := by
  have h : PrimrecPred (fun a => ∀ i, |val (v a i)| < val (r a)) := by
    apply all_pr
    intro i
    exact (ltQ_pr.comp (absQ_pr.comp (Primrec.fin_app.comp hv (.const i))) hr).of_eq
      (fun _ => by simp [ltQ_iff])
  apply ((ltQ_pr.comp (.const (natQ 0)) hr).and h).of_eq
  intro a
  simp only [ltQ_iff,nat_val,Nat.cast_zero]
  constructor
  · rintro ⟨hp,hu⟩
    exact (pi_norm_lt_iff hp).mpr hu
  · intro hu
    have hp := (norm_nonneg _).trans_lt hu
    exact ⟨hp,(pi_norm_lt_iff hp).mp hu⟩

theorem norm_gt_pr {v : α → Code n} {r : α → QCode} (hv : Primrec v) (hr : Primrec r)
    (hn : ∀ a, 0 ≤ val (r a)) :
    PrimrecPred (fun a => val (r a) < ‖fun i => val (v a i)‖) := by
  have h : PrimrecPred (fun a => ∀ i, ¬ val (r a) < |val (v a i)|) := by
    apply all_pr
    intro i
    exact (ltQ_pr.comp hr (absQ_pr.comp (Primrec.fin_app.comp hv (.const i)))).not.of_eq
      (fun _ => by simp [ltQ_iff])
  apply h.not.of_eq
  intro a
  rw [← not_le,pi_norm_le_iff_of_nonneg (hn a)]
  simp only [not_lt,Real.norm_eq_abs]

private theorem left_pr : Primrec (fun z : Net.Test => Net.rat z.2.1 z.2.2.1) :=
  Net.rat_pr.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))

private theorem right_pr : Primrec (fun z : Net.Test => Net.rat z.2.2.2.1 z.2.2.2.2) :=
  Net.rat_pr.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))

theorem near_pr (n : ℕ) : PrimrecPred (fun z : Net.Test =>
    ‖pt n z.1‖ + (z.2.2.2.1:ℝ)/z.2.2.2.2 < (z.2.1:ℝ)/z.2.2.1) := by
  apply (norm_lt_pr ((unpack_pr n).comp .fst) (subQ_pr.comp left_pr right_pr)).of_eq
  intro z
  simp only [sub_val,Net.rat_val,lt_sub_iff_add_lt]
  rfl

theorem far_pr (n : ℕ) : PrimrecPred (fun z : Net.Test =>
    (z.2.1:ℝ)/z.2.2.1 + (z.2.2.2.1:ℝ)/z.2.2.2.2 < ‖pt n z.1‖) := by
  apply (norm_gt_pr ((unpack_pr n).comp .fst) (addQ_pr.comp left_pr right_pr) ?_).of_eq
  · intro z
    simp only [add_val,Net.rat_val]
    rfl
  intro z
  simp only [add_val,Net.rat_val]
  positivity

end Plane.Euler.Cube
