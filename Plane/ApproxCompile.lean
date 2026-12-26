import Plane.ApproxMVT

/-! # Computing arbitrary mixed derivatives of a smooth field

A single search refines all the samples in the difference stencil.
The interval radius accounts for cancellation and roundoff, while
the mean value estimate controls the step size error.
-/
noncomputable section
namespace Plane.Approx
open Euler.Net Scalar.Numeric Filter

abbrev Majorant := ℕ × ℕ × ℕ → ℕ

def precision (q : Query) := 2 * (q.2.2.2.2 + 1)

def points (B : Majorant) (q : Query) : Stencil :=
  let w := q.2.2.2.1
  let m := B (q.1, q.2.1 + 1, 1 + w.length)
  stencil (denominator w.length m (precision q)) q.2.2.1 w

private theorem precision_pr : Primrec precision :=
  Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))))

private theorem points_pr {B : Majorant} (hb : Primrec B) : Primrec (points B) := by
  have ht := Primrec.snd (α := ℕ) (β := ℕ × ℕ × List Bool × ℕ)
  have hi := Primrec.fst.comp (Primrec.snd.comp ht)
  have hw := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  have hn := Primrec.list_length.comp hw
  have hm := hb.comp (Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp ht)).pair
    (Primrec.nat_add.comp (.const 1) hn)))
  have hN := Primrec.nat_add.comp (Primrec.succ.comp hn)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp hm hn) precision_pr)
  exact stencil_pr hN hi hw

private theorem approximate {f : ℕ → Pt → ℝ} {A : Evaluation}
    (ha : Evaluates A f) {B : Majorant} (hb : Primrec B) :
    ∃ g : Query → QCode, Computable g ∧ ∀ q,
      |val (g q) - applyAt (points B q) (f q.1) 0| ≤ (1:ℝ) / precision q := by
  classical
  let W (q : Query) (n : ℕ) := enclosure A q.1 n (points B q)
  have hw : Primrec₂ W :=
    (enclosure_pr ha.prim (Primrec.fst.comp .fst) .snd ((points_pr hb).comp .fst)).to₂
  let P (q : Query) (n : ℕ) := ready (W q n) (precision q)
  have hp : PrimrecPred (fun p : Query × ℕ => P p.1 p.2) :=
    ready_pr.comp hw (precision_pr.comp .fst)
  have hex (q : Query) : ∃ n, P q n := by
    have h := enclosure_conv ha q.1 (points B q)
    have hr : 0 < val (rat 1 (precision q)) := by
      rw [rat_val]
      unfold precision
      positivity
    exact (h.good.and ((h.radius.eventually_lt_const hr).mono fun _ hn =>
      (ltQ_iff _ _).mpr hn)).exists
  have hfind := Computable.find (P := P) hp.computablePred hex
  refine ⟨fun q => (W q (Nat.find (hex q))).1,
    Computable.fst.comp (hw.to_comp.comp Computable.id hfind), fun q => ?_⟩
  obtain ⟨hv, hr⟩ := Nat.find_spec (hex q)
  rw [abs_sub_comm]
  refine (enclosure_sound ha q.1 _ (points B q) hv).trans ?_
  simpa only [rat_val, Nat.cast_one] using ((ltQ_iff _ _).mp hr).le

theorem compile {f : ℕ → Pt → ℝ} {A : Evaluation} (ha : Evaluates A f)
    (hb : Bounds f) : Name f := by
  obtain ⟨hs, B, hp, hm⟩ := hb
  obtain ⟨g, hg, hh⟩ := approximate ha hp
  refine ⟨g, hg, fun e R i w d hd hi => ?_⟩
  let q : Query := (e,R,i,w,d)
  have hD : 0 < precision q := by unfold precision; positivity
  have he := stencil_bound (hs e) i w (hm e (R+1) (1+w.length)) hi hD
  refine (abs_sub_le _ (applyAt (points B q) (f e) 0) _).trans
    ((add_le_add (hh q) he).trans ?_)
  change (1:ℝ) / ((2 * (d+1) : ℕ) : ℝ) + 1 / ((2 * (d+1) : ℕ) : ℝ) ≤ 1 / d
  rw [← add_div]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end Plane.Approx
