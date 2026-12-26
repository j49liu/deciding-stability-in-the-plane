import Plane.FocalCertificate

/-! # Uniform enumeration of the two strict alternatives -/
noncomputable section
namespace Plane.Focal.Exact
open Euler Finset

variable (D : Exact) (o : Oracle)
variable {β : Type} [Primcodable β] {w : β → Witness} {u : β → List Jet}
    {e N b i j k : β → ℕ}

theorem contribution_known (hw : Primrec w) (hu : Primrec u)
    (hj : Primrec j) (hk : Primrec k) (hi : Primrec i) :
    D.Known (fun x => D.contribution (w x) (u x) (j x) (k x) (i x)) := by
  have hd := Primrec.nat_sub.comp hj hi
  have hl := (Primrec.list_getD ([],[]) (α := Jet)).comp hu hd
  have hs := Primrec.succ.comp hd
  have ha := Primrec.ite (Primrec.eq.comp hi (.const 0)) (.const D.base)
    ((Primrec.list_getD ([] : Row)).comp hw hi)
  exact D.slope_known (Primrec.nat_add.comp hi (.const 2)) ha hk
    (D.value_known hs (Primrec.fst.comp hl) hk)
    (D.value_known hs (Primrec.snd.comp hl) hk)

theorem check_re (hw : Primrec w) (hu : Primrec u) (hN : Primrec N)
    (hb : Primrec b) (hj : Primrec j) (hk : Primrec k) :
    REPred (fun x => D.check (w x) (u x) (N x) (b x) (j x) (k x)) := by
  have hl := Known.sum (D := D) (f := fun x i => D.contribution (w x) (u x) (j x) (k x) i)
    (Primrec.succ.comp hj) (D.contribution_known (hw.comp .fst) (hu.comp .fst)
      (hj.comp .fst) (hk.comp .fst) .snd)
  have hd := Primrec.succ.comp (Primrec.nat_div.comp hj (.const 2))
  have hr := Known.ite (Primrec.eq.comp hj hN) ((Known.code D hb).mul
    (((Known.one D).add ((Known.nat D hk).pow (.const 2))).pow hd)) (Known.zero D)
  exact hl.eq_re hr

theorem certificate_re (hw : Primrec w) (hu : Primrec u) (hN : Primrec N)
    (hb : Primrec b) (he : Primrec e) :
    REPred (fun x => D.Certificate o (e x) (N x) (b x) (w x) (u x)) := by
  unfold Certificate
  apply both
  · apply enum_all (Primrec.succ.comp hN)
    exact pre o.re ((he.comp .fst).pair (Primrec.snd.pair
      ((Primrec.list_getD ([],[]) (α := Jet)).comp (hu.comp .fst) .snd)))
  · apply enum_all (Primrec.succ.comp hN)
    apply enum_all (Primrec.nat_add.comp Primrec.snd (.const 3))
    have hx : Primrec (fun y : (β × ℕ) × ℕ => y.1.1) := Primrec.fst.comp .fst
    exact D.check_re (hw.comp hx) (hu.comp hx) (hN.comp hx) (hb.comp hx)
      (Primrec.snd.comp .fst) .snd

theorem test_re {P : ℝ → Prop} (hp : REPred (fun b => P (D.val b))) :
    REPred (D.Test o P) := by
  unfold Test
  apply enum_exists
  apply enum_exists
  apply enum_exists
  apply enum_exists
  have h₃ := Primrec.fst (α := ((ℕ × ℕ) × ℕ) × Witness) (β := List Jet)
  have h₂ := Primrec.fst.comp h₃
  have h₁ := Primrec.fst.comp h₂
  refine both (pre (P := fun b => P (D.val b)) hp (Primrec.snd.comp h₂)) ?_
  exact D.certificate_re o (Primrec.snd.comp h₃) .snd
    (Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp (Primrec.snd.comp h₁)))
    (Primrec.snd.comp h₂) (Primrec.fst.comp h₁)

/-- Given names of exact homogeneous jets, both strict predicates are c.e.
The enumeration uses a single finite certificate. It imposes no condition
on the behavior of the jet enumerator outside the promise set. -/
theorem uniform {f : ℕ → ℂ → ℂ} {S : ℕ → Prop}
    (h : ∀ e, S e → Return.Rotation.Field (f e))
    (ha : ∀ e, S e → ∃ F, D.Accurate o e F ∧ F 0 = J ∧ Taylor F () (f e)) :
    ∃ L R : ℕ → Prop, REPred L ∧ REPred R ∧ ∀ e, S e →
      (L e ↔ ODE.LAS (f e)) ∧ (R e ↔ ¬ ODE.LS (f e)) := by
  refine ⟨_,_,D.test_re o (P := fun x => x < 0) D.neg_re,D.test_re o (P := fun x => 0 < x) D.pos_re,fun e he => ?_⟩
  obtain ⟨F,hF,hJ,hT⟩ := ha e he
  exact hF.decides hJ hT (h e he)

/-- The same result with the jet names tied directly to actual coefficients
of a convergent power series. -/
theorem uniform_series {f : ℕ → ℂ → ℂ} {S : ℕ → Prop}
    (h : ∀ e, S e → Return.Rotation.Field (f e))
    (ha : ∀ e, S e → ∃ p, HasFPowerSeriesAt (f e) p 0 ∧
      D.Accurate o e (diagonal (fun _ => p))) :
    ∃ L R : ℕ → Prop, REPred L ∧ REPred R ∧ ∀ e, S e →
      (L e ↔ ODE.LAS (f e)) ∧ (R e ↔ ¬ ODE.LS (f e)) := by
  apply D.uniform o h
  intro e he
  obtain ⟨p,hp,hF⟩ := ha e he
  exact ⟨_,hF,linear_jet (g := fun _ => f e) (fun _ => hp) (fun _ => (h e he).linear),
    Taylor.of_series hp (h e he).zero (fun _ _ => rfl)⟩

end Plane.Focal.Exact
