import Plane.SampleBox
import Plane.CutoffDefs

/-!
# Rational enclosures at the flat cutoff

For center c and radius r, evaluate the active expression only if c > r.
Otherwise the true input x satisfies x ≤ 2r. Since the cutoff lies between
zero and x when x is positive, a ball about zero of radius 2r suffices.
-/
noncomputable section
namespace Plane.Gate.Sample
open Euler.Net Filter Scalar.Numeric
open Return.Cutoff (d χ)
open Return.Focus (Evaluable)

theorem chi_le {x : ℝ} (hx : 0 < x) : χ x ≤ x := by
  have he (u : ℝ) : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [χ, ite_eq_left hx, d, Real.exp_neg, one_div]
  exact (inv_anti₀ (inv_pos.mpr hx) ((he x⁻¹).trans (he _))).trans_eq (inv_inv x)

private def positive (b : Box) (n : ℕ) :=
  Box.exp (Box.neg (Box.exp (Box.inv b) n)) n

private def overlap (b : Box) : Box :=
  (natQ 0,addQ b.2.1 b.2.1,b.2.2)

private def cutoff (b : Box) (n : ℕ) :=
  if ltQ b.2.1 b.1 then positive b n else overlap b

private theorem cutoff_pr : Primrec₂ cutoff := by
  have h := Primrec.fst (α := Box) (β := ℕ)
  have hc := Primrec.fst.comp h
  have hr := Primrec.fst.comp (Primrec.snd.comp h)
  have hv := Primrec.snd.comp (Primrec.snd.comp h)
  have hp : Primrec₂ positive :=
    Box.exp_pr.comp (Box.neg_pr.comp (Box.exp_pr.comp (Box.inv_pr.comp .fst) .snd)) .snd
  have ho : Primrec (fun p : Box × ℕ => overlap p.1) :=
    (Primrec.const (natQ 0)).pair ((addQ_pr.comp hr hr).pair hv)
  exact Primrec.ite (ltQ_pr.comp hr hc) hp ho

variable {b : Box} {n : ℕ} {x : ℝ}

private theorem positive_input (hb : Box.Contains b x) (h : ltQ b.2.1 b.1) : 0 < x := by
  rw [ltQ_iff] at h
  linarith [(abs_le.mp hb).1]

private theorem exp_valid (h : Box.Valid (Box.exp b n)) : Box.Valid b := by
  simp only [Box.Valid, Box.exp, Bool.and_eq_true] at h
  exact h.1

private theorem cutoff_sound (ha : Box.Valid b → Box.Contains b x)
    (hv : Box.Valid (cutoff b n)) : Box.Contains (cutoff b n) (χ x) := by
  unfold cutoff at hv ⊢
  split
  next h =>
    rw [ite_eq_left h] at hv
    unfold positive at hv ⊢
    have he := exp_valid hv
    change Box.Valid (Box.exp (Box.inv b) n) at he
    have hi := exp_valid he
    have hb : Box.Contains b x := ha (by
      simp only [Box.Valid,Box.inv,Bool.and_eq_true] at hi
      exact hi.1)
    rw [χ,ite_eq_left (positive_input hb h),d,one_div]
    have hh := ((hb.inv hi).2.exp he).neg.exp hv
    exact hh
  next h =>
    rw [ite_eq_right h] at hv
    have hb := ha hv
    have hr := hb.nonneg
    simp only [Box.Contains,overlap,nat_val,Nat.cast_zero,sub_zero,add_val]
    by_cases hx : 0 < x
    · rw [abs_of_nonneg (show 0 ≤ χ x by rw [χ,ite_eq_left hx,d]; exact (Real.exp_pos _).le)]
      rw [ltQ_iff,not_lt] at h
      apply (chi_le hx).trans
      linarith [(abs_le.mp hb).2]
    · simp [χ,hx,hr]

private theorem conv_congr {A B : ℕ → Box} (h : Box.Converges A atTop x)
    (he : A =ᶠ[atTop] B) : Box.Converges B atTop x :=
  ⟨h.center.congr' (he.mono fun _ h => congrArg (fun b : Box => val b.1) h),
    h.radius.congr' (he.mono fun _ h => congrArg (fun b : Box => val b.2.1) h),
    (h.good.and he).mono fun _ h => h.2 ▸ h.1⟩

private theorem cutoff_conv {A : ℕ → Box} (h : Box.Converges A atTop x)
    (ha : ∀ n, Box.Valid (A n) → Box.Contains (A n) x) :
    Box.Converges (fun n => cutoff (A n) n) atTop (χ x) := by
  by_cases hx : 0 < x
  · have hp : Box.Converges (fun n => positive (A n) n) atTop (χ x) := by
      rw [χ,ite_eq_left hx,d,one_div]
      exact (((h.inv hx.ne').exp tendsto_id).neg).exp tendsto_id
    apply conv_congr hp
    filter_upwards [h.radius.eventually_lt h.center hx] with n hn
    exact (ite_eq_left ((ltQ_iff _ _).mpr hn)).symm
  · have ho : Box.Converges (fun n => overlap (A n)) atTop (χ x) := by
      rw [χ,ite_eq_right hx]
      refine ⟨?_,?_,h.good⟩
      · simp only [overlap,nat_val,Nat.cast_zero]
        exact tendsto_const_nhds
      · simpa only [overlap,add_val,add_zero] using h.radius.add h.radius
    apply conv_congr ho
    filter_upwards [h.good] with n hn
    exact (ite_eq_right (fun hp => hx (positive_input (ha n hn) hp))).symm

theorem chi {f : ℕ → Pt → ℝ} (hf : Evaluable f) :
    Evaluable (fun e p => χ (f e p)) := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨_,cutoff_pr.comp hA.prim (Primrec.snd.comp .snd),?_,?_⟩
  · exact fun e i n => cutoff_sound (hA.sound e i n)
  · exact fun e i => cutoff_conv (hA.conv e i) (hA.sound e i)

end Plane.Gate.Sample
