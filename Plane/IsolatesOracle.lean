import Plane.Isolates
import Plane.QuinticNames
import Plane.NetSineBounds

/-!
# Approximation oracles alone do not semidecide analytic isolation

The zeros of (x²+y²−a x, 0) form a circle through zero if a is nonzero.
It collapses to the isolated origin at a = 0. A uniformly approximable
dyadic coefficient can be zero exactly on the nonhalting set.
-/

noncomputable section
namespace Plane.Isolates.OracleExample
open Euler Euler.Net Scalar Numeric

def field (a : ℝ) (z : Pt) : Pt := ![z 0 ^ 2 + z 1 ^ 2 - a*z 0,0]

theorem analytic (a : ℝ) (z : Pt) : AnalyticAt ℝ (field a) z := by
  have hx (i : Fin 2) : AnalyticAt ℝ (fun x : Pt => x i) z :=
    (Sine.coord i).analytic 0 z (Set.mem_univ _)
  apply AnalyticAt.pi (f := fun i x => field a x i)
  intro i
  fin_cases i
  · exact ((hx 0).pow 2 |>.add ((hx 1).pow 2)).sub (analyticAt_const.mul (hx 0))
  · exact analyticAt_const

theorem isolated_iff (a : ℝ) : Isolated (field a) ↔ a = 0 := by
  constructor
  · rintro ⟨_,r,hr,h⟩
    by_contra ha
    let w (t : ℝ) : Pt := ![a*t^2/(1+t^2),a*t/(1+t^2)]
    have hc : Continuous w := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [w] <;> fun_prop (disch := intro; positivity)
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) r hr
    let t := δ/2
    have ht' : 0 < t := half_pos hδ
    have hsmall : dist (w t) (w 0) < r := hδ' (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht']
      exact half_lt_self hδ)
    have hw : w 0 = 0 := by funext i; fin_cases i <;> simp [w]
    have hz : ‖w t‖ < r := by simpa [Metric.mem_ball,hw] using hsmall
    have he : field a (w t) = 0 := by
      funext i
      fin_cases i <;> simp [field,w]
      field_simp
      ring
    have hh := congrFun (h _ hz he) 1
    simp only [w,Matrix.cons_val_one,Matrix.cons_val_zero,Pi.zero_apply] at hh
    exact (div_ne_zero (mul_ne_zero ha ht'.ne') (by positivity : 1+t^2 ≠ 0)) hh
  · rintro rfl
    refine ⟨by funext i; fin_cases i <;> simp [field],1,one_pos,fun z _ hz => ?_⟩
    have h := congrFun hz 0
    simp [field] at h
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0),sq_nonneg (z 1)]


theorem bound :
    ∃ b : ℕ × ℕ → ℕ, Primrec b ∧ ∀ e R, Bounds (field (Quintic.param e)) R (b (e,R)) := by
  have h : Sine (fun _ : ℕ => fun z : Pt => z 0 ^ 2 + z 1 ^ 2) :=
    ((Sine.coord 0).pow _).add ((Sine.coord 1).pow _)
  obtain ⟨m,hm,hs⟩ := sine_scalar_bound h
  refine ⟨fun z => m z + (z.2+1),Primrec.nat_add.comp hm (Primrec.succ.comp .snd),fun e R => ?_⟩
  have hp : |Quintic.param e| ≤ 1 := by
    simpa [Quintic.approx] using (Quintic.accuracy e 0).1
  have hx (z : Pt) : |z 0| ≤ ‖z‖ := norm_le_pi_norm z 0
  constructor
  · intro x hx'
    rw [norm_point]
    simp only [field,Matrix.cons_val_zero,Matrix.cons_val_one,abs_zero,Nat.cast_add,Nat.cast_one]
    refine max_le ((abs_sub ..).trans (add_le_add (hs e R x x hx' hx').1 ?_)) (by positivity)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans ((hx x).trans hx')
  · intro x y hx' hy'
    rw [norm_point]
    simp only [field,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.sub_apply,sub_zero,abs_zero,
      Nat.cast_add,Nat.cast_one]
    rw [add_mul,sub_sub_sub_comm,← mul_sub]
    refine max_le ((abs_sub ..).trans (add_le_add (hs e R x y hx' hy').2 ?_)) (by positivity)
    rw [abs_mul]
    exact mul_le_mul (hp.trans (by simp)) (hx (x-y)) (abs_nonneg _) (by positivity)


def size (i : ℕ) := (unpack i).1.1 + (unpack i).1.2.1 + 1

private theorem size_bound (i : ℕ) : |pt i 0| ≤ size i := by
  rw [pt_zero,val,size,abs_div,abs_of_pos (by positivity : (0:ℝ) < (unpack i).1.2.2+1)]
  push_cast
  refine (div_le_self (abs_nonneg _) (by simp)).trans ?_
  exact (abs_sub ..).trans (by simp)

def output (e d i : ℕ) :=
  let x := (unpack i).1
  let y := (unpack i).2
  let a := Quintic.approx e (d * size i)
  Encodable.encode (subQ (addQ (mulQ x x) (mulQ y y)) (mulQ a x),natQ 0)

theorem output_pr : Primrec (fun z : ℕ × ℕ × ℕ => output z.1 z.2.1 z.2.2) := by
  have hu := unpack_pr.comp (Primrec.snd.comp
    (Primrec.snd (α := ℕ) (β := ℕ × ℕ)))
  have hx := Primrec.fst.comp hu
  have hy := Primrec.snd.comp hu
  have hs := Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp hx)
    (Primrec.fst.comp (Primrec.snd.comp hx)))
  have ha := Quintic.approx_pr.comp .fst (Primrec.nat_mul.comp (Primrec.fst.comp .snd) hs)
  exact Primrec.encode.comp ((subQ_pr.comp
    (addQ_pr.comp (mulQ_pr.comp hx hx) (mulQ_pr.comp hy hy)) (mulQ_pr.comp ha hx)).pair
    (.const (natQ 0)))

theorem output_error (e d i : ℕ) (hd : 0 < d) :
    ‖pt (output e d i) - field (Quintic.param e) (pt i)‖ ≤ 1/(d:ℝ) := by
  let n := d * size i
  have he : (d:ℝ)*(size i) < (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  have hb : |val (Quintic.approx e n) - Quintic.param e| * |pt i 0| ≤ 1/(d:ℝ) := by
    apply (mul_le_mul (Quintic.accuracy e n).1 (size_bound i)
      (abs_nonneg _) (by positivity)).trans
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [norm_point]
  simp only [field,Pi.sub_apply,output,pt_zero,pt_one,unpack_encode,Matrix.cons_val_zero,
    Matrix.cons_val_one,nat_val,Nat.cast_zero,sub_zero,abs_zero,sub_val,add_val,mul_val,sq]
  refine max_le ?_ (by positivity)
  rw [sub_sub_sub_cancel_left,← sub_mul,abs_mul,abs_sub_comm]
  exact hb

private theorem make_oracle {F : ℕ → Pt → Pt}
    {u : ℕ → ℕ → ℕ → ℕ}
    (hu : Primrec (fun z : ℕ × ℕ × ℕ => u z.1 z.2.1 z.2.2))
    (he : ∀ e d i : ℕ, 0 < d → ‖pt (u e d i) - F e (pt i)‖ ≤ 1/(d:ℝ))
    {b : ℕ × ℕ → ℕ} (hb : Primrec b) (h : ∀ e R, Bounds (F e) R (b (e,R))) :
    ∃ o : Oracle, ∀ e, Accurate o e (F e) := by
  have hb' : PrimrecPred (fun z : ℕ × ℕ × ℕ => b (z.1,z.2.1) = z.2.2) :=
    Primrec.eq.comp (hb.comp (Primrec.fst.pair (Primrec.fst.comp .snd))) (Primrec.snd.comp .snd)
  have hc : PrimrecPred (fun z : ℕ × ℕ × ℕ × ℕ => u z.1 z.2.1 z.2.2.1 = z.2.2.2) :=
    Primrec.eq.comp (hu.comp (Primrec.fst.pair ((Primrec.fst.comp .snd).pair
      (Primrec.fst.comp (Primrec.snd.comp .snd))))) (Primrec.snd.comp (Primrec.snd.comp .snd))
  let o : Oracle := ⟨fun e R M => b (e,R) = M,fun e d i j => u e d i = j,
    hb'.computablePred.to_re,hc.computablePred.to_re⟩
  refine ⟨o,fun e => ⟨fun R => ⟨_,rfl⟩,?_,fun d _ i => ⟨_,rfl⟩,?_⟩⟩
  · rintro R _ rfl
    exact h e R
  · rintro d hd i _ rfl
    exact he _ _ _ hd

theorem oracle : ∃ o : Oracle, ∀ e, Accurate o e (field (Quintic.param e)) := by
  obtain ⟨b,hb,h⟩ := bound
  exact make_oracle (u := output) output_pr output_error hb h

theorem not_re : ¬ REPred (fun e => Isolated (field (Quintic.param e))) := by
  intro h
  apply Machine.predicate_not_computable
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨Machine.predicate_re,h.of_eq ?_⟩
  intro e
  rw [isolated_iff,← Quintic.param_ne,not_ne_iff]

theorem counterexample :
    ∃ (o : Oracle) (X : ℕ → Pt → Pt),
      (∀ e, X e 0 = 0 ∧ (∀ z, AnalyticAt ℝ (X e) z) ∧ Accurate o e (X e)) ∧
      ¬ REPred (fun e => Isolated (X e)) := by
  obtain ⟨o,ho⟩ := oracle
  refine ⟨o,fun e => field (Quintic.param e),fun e => ⟨?_,analytic _,ho e⟩,not_re⟩
  funext i
  fin_cases i <;> simp [field]

end Plane.Isolates.OracleExample
