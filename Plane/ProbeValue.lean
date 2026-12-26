import Plane.ProbeCompact

/-! # Rational evaluation of real functions of the two mesh parameters -/
noncomputable section
namespace Plane.Probe
open Euler Euler.Net Scalar Numeric Set Metric Filter Topology

variable {α β : Type} [Primcodable α] {D : Region α}
  {P : Region α} {f g : α → Pt → ℝ}

theorem Tested.precomp [Primcodable β] (h : Tested D P) {u : β → α} (hu : Primrec u) :
    Tested (fun b => D (u b)) (fun b => P (u b)) := by
  obtain ⟨T,ht,hs,hc⟩ := h
  exact ⟨_,pre ht ((hu.comp .fst).pair .snd),fun b => hs (u b),fun b => hc (u b)⟩

def Known (D : Region α) (f : α → Pt → ℝ) : Prop :=
  Tested (fun z : α × QCode × QCode => D z.1)
    (fun z x => |f z.1 x - val z.2.1| < val z.2.2)

theorem Known.ball [Primcodable β] (h : Known D f) {u : β → α} (hu : Primrec u)
    {q r : β → QCode} (hq : Primrec q) (hr : Primrec r) :
    Tested (fun b => D (u b)) (fun b x => |f (u b) x - val (q b)| < val (r b)) :=
  Tested.precomp h (hu.pair (hq.pair hr))

theorem Known.precomp [Primcodable β] (h : Known D f) {u : β → α} (hu : Primrec u) :
    Known (fun b => D (u b)) (fun b => f (u b)) :=
  h.ball (hu.comp .fst) (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)

theorem Known.weaken {D' : Region α} (h : Known D f) (hh : ∀ a x, D' a x → D a x) :
    Known D' f := Tested.weaken h (fun z => hh z.1)

theorem Known.eq (h : Known D f) (he : ∀ a x, f a x = g a x) : Known D g :=
  (show f = g from funext fun a => funext (he a)) ▸ h

theorem test_lt {u v : α → QCode} (hu : Primrec u) (hv : Primrec v) :
    Tested D (fun a _ => val (u a) < val (v a)) :=
  Tested.const ((ltQ_pr.comp hu hv).computablePred.to_re.of_eq (fun _ => ltQ_iff _ _))

theorem Known.const {q : α → QCode} (hq : Primrec q) :
    Known D (fun a _ => val (q a)) := by
  apply (test_lt (absQ_pr.comp (subQ_pr.comp (hq.comp .fst) (Primrec.fst.comp .snd)))
    (Primrec.snd.comp .snd)).iff
  intros
  simp

theorem Known.approx [Denumerable β] {A : α → β → Pt → Prop} {B : α × β → Box}
    (ht : Tested (fun z : α × β => D z.1) (fun z x => A z.1 z.2 x)) (hb : Primrec B)
    (hs : ∀ a x, D a x → ∀ b, A a b x → Box.Contains (B (a,b)) (f a x))
    (hc : ∀ a x, D a x → ∀ ε : ℝ, 0 < ε → ∃ b, A a b x ∧ val (B (a,b)).2.1 < ε) :
    Known D f := by
  let g (z : (α × QCode × QCode) × β) := (z.1.1,z.2)
  have hg : Primrec g := (Primrec.fst.comp .fst).pair .snd
  let R (z : α × QCode × QCode) (b : β) (x : Pt) :=
    A z.1 b x ∧ val (addQ (absQ (subQ (B (z.1,b)).1 z.2.1)) (B (z.1,b)).2.1) < val z.2.2
  have hB := hb.comp hg
  have h := Tested.exists_ (D := fun z : α × QCode × QCode => D z.1) (R := R) ((ht.precomp hg).and
    (test_lt (addQ_pr.comp (absQ_pr.comp (subQ_pr.comp (Primrec.fst.comp hB)
      (Primrec.fst.comp (Primrec.snd.comp .fst)))) (Primrec.fst.comp (Primrec.snd.comp hB)))
      (Primrec.snd.comp (Primrec.snd.comp .fst))))
  unfold Known
  apply h.iff
  rintro ⟨a,q,r⟩ x hx
  simp only [R,add_val,abs_val,sub_val]
  constructor
  · rintro ⟨b,ha,he⟩
    have hu := hs a x hx b ha
    unfold Box.Contains at hu
    exact lt_of_le_of_lt (abs_sub_le _ (val (B (a,b)).1) _) (by linarith)
  intro hq
  obtain ⟨b,ha,he⟩ := hc a x hx _ (half_pos (sub_pos.mpr hq))
  have hu := hs a x hx b ha
  unfold Box.Contains at hu
  rw [abs_sub_comm] at hu
  exact ⟨b,ha,by linarith [abs_sub_le (val (B (a,b)).1) (f a x) (val q)]⟩

end Plane.Probe
