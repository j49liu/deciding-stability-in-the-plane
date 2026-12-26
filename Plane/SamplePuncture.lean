import Plane.JetProgram
import Plane.Puncture
import Plane.SampleBox
import Plane.Speed

/-!
# Certified values for interpolation at inverse squared radius

The exact coefficient program gives the Taylor polynomial on the
rational grid. A bound on the numerator of each rational argument
selects a disk for the certified tail. The origin is treated separately.
-/
noncomputable section
namespace Plane.Puncture
open Euler.Net Filter Topology Scalar.Numeric Interpolation
open Escape (coords)
open Return.Focus (Evaluable)
open Jet (Exact readQ)
open Return.Tail (coeff)

private abbrev Args := ℕ × ℕ × ℕ

private def diskIndex (q : QCode) := q.1 + q.2.1

private theorem disk_bound (q : QCode) : ‖readQ q‖ ≤ (diskIndex q : ℝ) := by
  rw [readQ,Complex.norm_real,Real.norm_eq_abs,diskIndex,Nat.cast_add,val,abs_div,
    abs_of_pos (by positivity : 0 < (q.2.2:ℝ) + 1)]
  rw [div_le_iff₀ (by positivity)]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_mul_of_one_le_right (by positivity) (by simp)

private theorem taylor_center {F : ℕ → Jet.Fn} (h : TaylorData F) {q : ℕ → QCode}
    (hq : Primrec q) {N : Args → ℕ} (hn : Primrec N) :
    Exact (fun p : Args => ∑ j ∈ Finset.range (N p),
      coeff (F p.1) j * readQ (q p.2.1) ^ j) := by
  apply Exact.sum (F := fun p j => coeff (F p.1) j * readQ (q p.2.1) ^ j) hn
  have hx : Exact (fun p : Args × ℕ => readQ (q p.1.2.1)) :=
    ⟨_, hq.comp (Primrec.fst.comp (Primrec.snd.comp .fst)), fun _ => rfl⟩
  exact (h.exactCoeff.comp ((Primrec.fst.comp .fst).pair .snd)).mul (hx.pow .snd)

private theorem dyadic {f : ℕ → Pt → ℝ} {a : Args → QCode} (ha : Primrec a)
    (hs : ∀ e i n, |f e (pt i) - val (a (e,i,n))| ≤ 1/(2:ℝ)^n) :
    Evaluable f := by
  let A : Evaluation := fun p => (a p,rat 1 (2^p.2.2),true)
  have hp : Primrec A := ha.pair ((rat_pr.comp (.const 1)
    ((Majorant.pow_pr 2).comp (Primrec.snd.comp .snd))).pair (.const true))
  refine ⟨A,hp,fun e i n _ => ?_,fun e i => ?_⟩
  · simpa only [Box.Contains,A,rat_val,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
      using hs e i n
  have ht : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_,?_,Eventually.of_forall fun _ => rfl⟩
  · apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro n
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact hs e i n
  · simpa only [A,rat_val,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using ht

theorem taylor_evaluates {F : ℕ → Jet.Fn} (h : TaylorData F) {u : Pt → ℝ}
    {q : ℕ → QCode} (hq : Primrec q) (hu : ∀ i, val (q i) = u (pt i)) :
    Evaluable (fun e p => (F e (u p)).re) := by
  obtain ⟨b,hb,ht⟩ := h.tail
  let N (p : Args) := b (p.1,diskIndex (q p.2.1),p.2.2)
  have hd : Primrec diskIndex := Primrec.nat_add.comp .fst (Primrec.fst.comp .snd)
  have hn : Primrec N := hb.comp (Primrec.fst.pair
    (((hd.comp hq).comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)))
  obtain ⟨a,ha,hc⟩ := taylor_center h hq hn
  apply dyadic ha
  intro e i n
  have he := (ht e (diskIndex (q i)) n (N (e,i,n)) le_rfl _ (disk_bound (q i))).2.2
  have hc' := hc (e,i,n)
  dsimp only at hc'
  rw [← hc'] at he
  simpa only [Complex.sub_re,readQ,Complex.ofReal_re,hu] using
    (Complex.abs_re_le_norm _).trans he

private def inverse (i : ℕ) :=
  let p := unpack i
  invQ (addQ (mulQ p.1 p.1) (mulQ p.2 p.2))

private theorem inverse_pr : Primrec inverse := by
  have hx := Primrec.fst.comp unpack_pr
  have hy := Primrec.snd.comp unpack_pr
  exact invQ_pr.comp (addQ_pr.comp (mulQ_pr.comp hx hx) (mulQ_pr.comp hy hy))

private theorem inverse_eq (i : ℕ) : val (inverse i) = (‖coords.symm (pt i)‖^2)⁻¹ := by
  simp only [inverse,inv_val,add_val,mul_val,Complex.sq_norm,Complex.normSq_apply]
  rfl

variable {R : ℕ → ℕ → Prop} (w : Schedule R)

theorem flat_evaluates :
    ∃ A, Evaluates A (fun e p => flat w e (‖coords.symm p‖^2)) := by
  have h := taylor_evaluates (profile_program w)
    (u := fun p => (‖coords.symm p‖^2)⁻¹) inverse_pr inverse_eq
  have he : (fun e p => flat w e (‖coords.symm p‖^2)) =
      fun e p => if p = 0 then 0 else
        (extension w e (((‖coords.symm p‖^2)⁻¹ : ℝ) : ℂ)).re := by
    funext e p
    by_cases hp : p = 0
    · simp [hp,flat]
    have hz : coords.symm p ≠ 0 := (map_ne_zero_iff _ coords.symm.injective).mpr hp
    rw [flat_pos w e (by positivity),ite_eq_right hp,← extends_real,Complex.ofReal_re]
  rw [he]
  exact h.zero_at_origin


private theorem radial_evaluates {f : ℕ → ℝ → ℝ}
    (hc : Evaluable (fun e p => f e (‖coords.symm p‖^2))) (j : Fin 2) :
    ∃ A, Evaluates A (fun e p => coords (Radial.field (f e) (coords.symm p)) j) := by
  have hx := Evaluable.coord 0
  have hy := Evaluable.coord 1
  fin_cases j
  · change Evaluable (fun e p => (Radial.field (f e) (coords.symm p)).re)
    simp only [Radial.field,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_add,one_mul]
    exact (hc.mul hx).sub hy
  · change Evaluable (fun e p => (Radial.field (f e) (coords.symm p)).im)
    simp only [Radial.field,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_add,one_mul]
    exact (hc.mul hy).add hx

theorem field_evaluates (j : Fin 2) :
    ∃ A, Evaluates A (fun e p => coords (Radial.field (flat w e) (coords.symm p)) j) :=
  radial_evaluates (f := flat w) (flat_evaluates w) j

theorem neg_field_evaluates (j : Fin 2) :
    ∃ A, Evaluates A (fun e p => coords (Radial.field (-flat w e) (coords.symm p)) j) :=
  radial_evaluates (f := fun e => -flat w e) (Evaluable.neg (flat_evaluates w)) j

end Plane.Puncture
