import Plane.NetSineBounds
import Scalar.AnalyticBall

/-!
# Certified evaluation at the points of the rational grid

At stage n, every sine in a formula uses the same Taylor index n.
Only a valid enclosure whose radius is below the requested tolerance
can certify the output code.
-/

noncomputable section
namespace Plane.Euler.Net
open Scalar.Numeric Filter

abbrev Evaluation := ℕ × ℕ × ℕ → Box

structure Evaluates (A : Evaluation) (f : ℕ → Pt → ℝ) : Prop where
  prim : Primrec A
  sound : ∀ e i n, Box.Valid (A (e,i,n)) → Box.Contains (A (e,i,n)) (f e (pt i))
  conv : ∀ e i, Box.Converges (fun n => A (e,i,n)) atTop (f e (pt i))

private theorem exact_eval {f : ℕ → Pt → ℝ} {q : ℕ × ℕ → QCode}
    (hq : Primrec q) (h : ∀ e i, val (q (e,i)) = f e (pt i)) :
    ∃ A, Evaluates A f := by
  refine ⟨fun z => Box.pt (q (z.1,z.2.1)),Box.pt_pr.comp
    (hq.comp (Primrec.fst.pair (Primrec.fst.comp .snd))),?_,?_⟩
  · intro e i n _
    rw [← h e i]
    exact Box.pt_contains _
  · intro e i
    rw [← h e i]
    exact Box.const_converges (l := atTop (α := ℕ)) (q (e,i))

theorem sine_values {f : ℕ → Pt → ℝ} (h : Sine f) : ∃ A, Evaluates A f := by
  induction h with
  | const z =>
    cases z with
    | ofNat n => exact exact_eval (.const (natQ n)) (by simp)
    | negSucc n => exact exact_eval (.const (negQ (natQ (n+1)))) (by simp)
  | param => exact exact_eval (natQ_pr.comp .fst) (by simp)
  | coord j =>
    fin_cases j
    · exact exact_eval (Primrec.fst.comp (unpack_pr.comp .snd)) (fun _ _ => rfl)
    · exact exact_eval (Primrec.snd.comp (unpack_pr.comp .snd)) (fun _ _ => rfl)
  | add _ _ ih ig =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := ig
    refine ⟨_,Box.add_pr.comp hA.prim hB.prim,?_,fun e i => (hA.conv e i).add (hB.conv e i)⟩
    intro e i n hv
    simp only [Box.Valid,Box.add,Bool.and_eq_true] at hv
    exact (hA.sound _ _ _ hv.1).add (hB.sound _ _ _ hv.2)
  | mul _ _ ih ig =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := ig
    refine ⟨_,Box.mul_pr.comp hA.prim hB.prim,?_,fun e i => (hA.conv e i).mul (hB.conv e i)⟩
    intro e i n hv
    simp only [Box.Valid,Box.mul,Bool.and_eq_true] at hv
    exact (hA.sound _ _ _ hv.1).mul (hB.sound _ _ _ hv.2)
  | sin _ _ ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨_,Box.sin_pr.comp hA.prim (Primrec.snd.comp .snd),?_,
      fun e i => (hA.conv e i).sin tendsto_id⟩
    intro e i n hv
    apply Box.Contains.sin _ hv
    apply hA.sound
    simp only [Box.Valid,Box.sin,Bool.and_eq_true] at hv
    exact hv.1

def ready (b : Box) (d : ℕ) : Prop := Box.Valid b ∧ ltQ b.2.1 (rat 1 d)

theorem ready_pr : PrimrecRel ready := PrimrecPred.and
  (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp .fst)) (.const true))
  (ltQ_pr.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) (rat_pr.comp (.const 1) .snd))

theorem ready_eventually {A : Evaluation} {f : ℕ → Pt → ℝ} (h : Evaluates A f)
    (e i d : ℕ) (hd : 0 < d) : ∀ᶠ n in atTop, ready (A (e,i,n)) d := by
  have hc := h.conv e i
  have hp : (0:ℝ) < val (rat 1 d) := by rw [rat_val]; positivity
  exact hc.good.and ((hc.radius.eventually_lt_const hp).mono fun _ hn => (ltQ_iff _ _).mpr hn)

theorem ready_bound {A : Evaluation} {f : ℕ → Pt → ℝ} (h : Evaluates A f)
    {e i d n : ℕ} (ha : ready (A (e,i,n)) d) :
    |val (A (e,i,n)).1 - f e (pt i)| ≤ (1:ℝ)/d := by
  rw [abs_sub_comm]
  apply (h.sound e i n ha.1).trans
  simpa only [rat_val,Nat.cast_one] using ((ltQ_iff _ _).mp ha.2).le

end Plane.Euler.Net
