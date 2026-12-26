import Plane.AlgebraicSeriesClip

/-! # Evaluating the exact Taylor table at a clipped rational point -/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler Euler.Net ChooseRay Focal.Exact Scalar.Numeric
open Isolates (atIndex polynomial homogeneous Valid)
open Finset

private theorem inverse_succ (D : Focal.Exact)
    (eq : ComputablePred (fun p : ℕ × ℕ => D.val p.1 = D.val p.2)) : D.Known (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) := by
  obtain ⟨g,hg,he⟩ := (Known.nat D (Primrec.id (α := ℕ))).add (Known.one D)
  obtain ⟨c,hc⟩ := D.rat 1
  let T (x : ℕ × ℕ) := D.val (D.mul x.2 (g x.1)) = D.val c
  have ht : ComputablePred T := by
    obtain ⟨d,h⟩ := eq
    exact ⟨fun x => d (D.mul x.2 (g x.1),c),h.comp
      ((D.mul_comp.comp Computable.snd (hg.comp .fst)).pair (.const c))⟩
  obtain ⟨dec,hdec⟩ := ht
  let _ : DecidablePred T := dec
  let P (n : ℕ) : ℕ →. Bool := fun i => Part.some (decide (T (n,i)))
  have hr : Partrec (fun n => Nat.rfind (P n)) := Partrec.rfind hdec.partrec
  have hv (n i : ℕ) : T (n,i) ↔ D.val i = 1/((n:ℝ)+1) := by
    simp only [T,D.mul_spec,he,hc,Rat.cast_one,id_eq]
    rw [eq_div_iff (by positivity)]
  have hd (n : ℕ) : (Nat.rfind (P n)).Dom := by
    obtain ⟨i,hi⟩ := D.rat (1 / ((n:ℚ)+1))
    have hu : T (n,i) := (hv n i).mpr (by simpa using hi)
    rw [Nat.rfind_dom]
    simpa [P] using (show ∃ i, T (n,i) from ⟨i,hu⟩)
  let f (n : ℕ) := (Nat.rfind (P n)).get (hd n)
  have hf : Computable f := hr.of_eq_tot (fun i => Part.get_mem _)
  refine ⟨f,hf,fun i => (hv i _).mp ?_⟩
  simpa [P,f] using Nat.rfind_spec (Part.get_mem (hd i))

private theorem rational : algebraicNames.Known Scalar.Numeric.val := by
  have ha := Known.nat algebraicNames (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
  have hb := Known.nat algebraicNames (Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ)))
  have hc := (inverse_succ algebraicNames algebraic_comparisons.2).comp (Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ)))
  unfold Scalar.Numeric.val
  simpa only [mul_one_div] using (ha.sub hb).mul hc

variable {α : Type} [Primcodable α] {d i j n T : α → ℕ}

private theorem coordinate (hi : Primrec i) (b : Fin 2) :
    algebraicNames.Known (fun x => pt (i x) b) := by
  fin_cases b
  · exact rational.comp (Primrec.fst.comp (unpack_pr.comp hi))
  · exact rational.comp (Primrec.snd.comp (unpack_pr.comp hi))

private theorem clipped (hd : Primrec d) (hi : Primrec i) (b : Fin 2) :
    algebraicNames.Known (fun x => clip (d x) (pt (i x)) b) := by
  let q (x : α) := if b = 0 then (unpack (i x)).1 else (unpack (i x)).2
  have hq : Primrec q := by
    unfold q
    split
    · exact Primrec.fst.comp (unpack_pr.comp hi)
    · exact Primrec.snd.comp (unpack_pr.comp hi)
  have he (x : α) : Scalar.Numeric.val (q x) = pt (i x) b := by
    fin_cases b <;> simp [q]
  let r (x : α) := rat 1 (halfIndex (d x)+1)
  have hr : Primrec r := rat_pr.comp (.const 1)
    (Primrec.succ.comp (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) hd)))
  have hm := Known.ite (ltQ_pr.comp hq (negQ_pr.comp hr))
    (rational.comp (negQ_pr.comp hr)) (rational.comp hq)
  have hp := Known.ite (ltQ_pr.comp hr hq) (rational.comp hr) hm
  convert hp using 1
  funext x
  simp only [clip,ltQ_iff,neg_val,he,r,rat_val,Nat.cast_one,Nat.cast_add]
  have hr := rad_pos (halfIndex (d x))
  unfold rad at hr ⊢
  split_ifs <;> simp only [min_def,max_def] <;> split_ifs <;> linarith

private theorem jet_known (hn : Primrec n) (hT : Primrec T) (hd : Primrec d)
    (hi : Primrec i) (b : Fin 2) :
    algebraicNames.Known (fun x => polynomial algebraicNames.val (n x) (T x)
      (clip (d x) (pt (i x))) b) := by
  simp only [polynomial,homogeneous,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Known.sum (Primrec.succ.comp hn)
  apply Known.sum (Primrec.succ.comp .snd)
  have hx : Primrec (fun p : (α × ℕ) × ℕ => p.1.1) := Primrec.fst.comp .fst
  have hk : Primrec (fun p : (α × ℕ) × ℕ => p.1.2) := Primrec.snd.comp .fst
  have hv := Isolates.at_pr.comp ((hT.comp hx).pair (hk.pair .snd))
  have hu := (((clipped hd hi 0).comp hx).pow .snd).mul
    (((clipped hd hi 1).comp hx).pow (Primrec.nat_sub.comp hk .snd))
  fin_cases b
  · exact hu.mul (Known.code _ (Primrec.fst.comp hv))
  · exact hu.mul (Known.code _ (Primrec.snd.comp hv))

def NearJet (n T d i j p : ℕ) :=
  ‖pt j - polynomial algebraicNames.val n T (clip d (pt i))‖ * (2*p : ℝ) < 1

theorem nearJet_re {p : α → ℕ} (hn : Primrec n) (hT : Primrec T) (hd : Primrec d)
    (hi : Primrec i) (hj : Primrec j) (hp : Primrec p) :
    REPred (fun x => NearJet (n x) (T x) (d x) (i x) (j x) (p x)) := by
  have hs := ((Known.one algebraicNames).add (Known.one _)).mul (Known.nat _ hp)
  have hh (b : Fin 2) := ((coordinate hj b).sub (jet_known hn hT hd hi b)).mul hs
  have ht (b : Fin 2) := both ((Known.one _).neg.lt_re (hh b)) ((hh b).lt_re (Known.one _))
  apply (both (ht 0) (ht 1)).of_eq
  intro x
  rw [NearJet,norm_point,max_mul_of_nonneg _ _ (by positivity),max_lt_iff]
  simp only [Pi.sub_apply,one_add_one_eq_two,← abs_lt]
  simp [abs_mul]

end Plane.AlgebraicSeries
