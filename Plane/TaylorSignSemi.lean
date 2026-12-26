import Plane.TaylorSignDefs
import Plane.TaylorJumpList

/-! # Certifying a query and its complement by finite halting claims -/

noncomputable section
namespace Plane.Foliate.TaylorSign
open Euler
open Focal.Exact (Known algebraicNames)
open BlowupJet (machine machine_re)
open Jump (Semi)

variable {α : Type} [Primcodable α] {e n h m : α → ℕ} {i : α → Fin 2} {q : α → Query}

private theorem coeff_re {c : α → Isolates.Coeff}
    (he : Primrec e) (hn : Primrec n) (hc : Primrec c) :
    REPred (fun x => machine (e x) (n x) 0 (c x)) := by
  have hm := machine_re
  unfold Isolates.Enumerable at hm
  have hp := Euler.pre hm (he.pair (hn.pair ((Primrec.const (0:ℕ)).pair hc)))
  exact hp

theorem nonzero_re (he : Primrec e) : REPred (fun x => Nonzero (e x)) := by
  unfold Nonzero
  apply enum_exists
  apply enum_exists
  have ht := Primrec.fst (α := α × ℕ) (β := Isolates.Coeff)
  exact both (coeff_re (he.comp (Primrec.fst.comp ht)) (Primrec.snd.comp ht) .snd)
    (BlowupJet.Eigen.ne_re (Known.code algebraicNames (Primrec.fst.comp .snd)) (Known.zero _))

theorem signed_re (he : Primrec e) (s t : Bool) :
    REPred (fun x => Signed (e x) s t) := by
  unfold Signed
  apply enum_exists
  apply both
  · apply enum_all Primrec.snd
    apply enum_exists
    have hx := Primrec.fst (α := (α × ℕ) × ℕ) (β := Isolates.Coeff)
    have hu := Primrec.fst.comp (Primrec.fst.comp hx)
    exact both (coeff_re (he.comp hu) (Primrec.snd.comp hx) .snd)
      ((Known.code algebraicNames (Primrec.fst.comp .snd)).eq_re (Known.zero _))
  apply enum_exists
  have hx := Primrec.fst (α := α × ℕ) (β := Isolates.Coeff)
  have hn := Primrec.snd.comp hx
  apply both (coeff_re (he.comp (Primrec.fst.comp hx)) hn .snd)
  exact (Known.zero _).lt_re ((Curve.sign_known (.const t)).mul
    (((Curve.sign_known (.const s)).pow hn).mul (Known.code _ (Primrec.fst.comp .snd))))

private theorem atom_semi {b : α → Bool} (he : Primrec e) (hb : Primrec b) (s : Bool) :
    Semi (fun x => Atom (e x) s (b x)) ∧ Semi (fun x => ¬ Atom (e x) s (b x)) := by
  have ht (u : Bool) := Semi.of_re (Primrec.eq.comp hb (.const u)).computablePred.to_re
  have hp := signed_re he s false
  have hn := nonzero_re he
  constructor
  · apply (((ht true).both (.of_re hp)).either ((ht false).both (.of_not_re hn))).of_eq
    intro x
    cases b x <;> simp [Atom]
  apply (((ht true).both (.of_not_re hp)).either ((ht false).both (.of_re hn))).of_eq
  intro x
  cases b x <;> simp [Atom]

theorem side_semi (hh : Primrec h) (hq : Primrec q) (hi : Primrec i) (hm : Primrec m)
    (s : Bool) :
    Semi (fun x => Side (h x) (q x) (i x) (m x) s) ∧
    Semi (fun x => ¬ Side (h x) (q x) (i x) (m x) s) := by
  have hx := Primrec.fst (α := α) (β := ℕ × Bool)
  have he := TaylorShear.recode_pr (Primrec.fst.comp .snd)
    (hh.comp hx) (hi.comp hx) (hm.comp hx)
  obtain ⟨hp,hn⟩ := atom_semi he (Primrec.snd.comp .snd) s
  refine ⟨Semi.list hq hp,?_⟩
  have hu := Semi.of_re (Jump.member_re (hq.comp hx) .snd)
  apply (Semi.some (P := fun x t => t ∈ q x ∧ ¬ Atom
    (TaylorShear.recode t.1 (h x) (i x) (m x)) s t.2) (hu.both hn)).of_eq
  intro x
  simp only [Side,not_forall,exists_prop]

theorem check_semi (z : Bool) :
    Semi (fun p : ℕ × Query × Fin 2 × ℕ => Check z p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h := Primrec.fst (α := ℕ) (β := Query × Fin 2 × ℕ)
  have hr := Primrec.snd (α := ℕ) (β := Query × Fin 2 × ℕ)
  have ht := Primrec.snd.comp hr
  have hu := side_semi h (Primrec.fst.comp hr) (Primrec.fst.comp ht) (Primrec.snd.comp ht)
  cases z
  · exact ((hu false).2.both (hu true).2).of_eq fun _ => by simp [Check]
  exact ((hu false).1.either (hu true).1).of_eq fun _ => by simp [Check]

end Plane.Foliate.TaylorSign
