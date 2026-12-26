import Plane.Gate
import Plane.SampleGateChi

/-! # Certified rational-grid values of the two cutoff fields -/
noncomputable section
namespace Plane.Gate
open Euler.Net Scalar.Numeric Filter
open Escape (coords)
open Return.Cutoff (d χ)
open Return.Focus (Evaluable)

namespace Sample

private def slopeQ (i : ℕ) := mulQ (unpack i).1 (invQ (unpack i).2)

private def radiusQ (i : ℕ) :=
  let u := unpack i
  invQ (addQ (mulQ u.1 u.1) (mulQ u.2 u.2))

private def image (i : ℕ) := Encodable.encode (slopeQ i,radiusQ i)

private theorem slopeQ_pr : Primrec slopeQ :=
  mulQ_pr.comp (Primrec.fst.comp unpack_pr) (invQ_pr.comp (Primrec.snd.comp unpack_pr))

private theorem radiusQ_pr : Primrec radiusQ := by
  have hx := Primrec.fst.comp unpack_pr
  have hy := Primrec.snd.comp unpack_pr
  exact invQ_pr.comp (addQ_pr.comp (mulQ_pr.comp hx hx) (mulQ_pr.comp hy hy))

private theorem image_pr : Primrec image :=
  Primrec.encode.comp (slopeQ_pr.pair radiusQ_pr)

private theorem slopeQ_eq (i : ℕ) : val (slopeQ i) = slope (coords.symm (pt i)) := by
  rw [slopeQ,mul_val,inv_val,slope,div_eq_mul_inv]
  rfl

private theorem radiusQ_eq (i : ℕ) : val (radiusQ i) = T (coords.symm (pt i)) := by
  simp only [radiusQ,inv_val,add_val,mul_val,T,one_div,Complex.sq_norm,Complex.normSq_apply]
  rfl

private theorem image_eq (i : ℕ) :
    pt (image i) = ![slope (coords.symm (pt i)), T (coords.symm (pt i))] := by
  simp only [← slopeQ_eq,← radiusQ_eq]
  rw [pt,image,unpack_encode]

private theorem gap_eval {U : ℕ → ℕ → Prop} {H : Escape.Formula} (h : BandScore U H) :
    Evaluable (fun e p => gap (H e) (coords.symm p)) := by
  have h₁ : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  apply h₁.sub
  obtain ⟨A,hA⟩ := sine_values h.syntax_
  refine ⟨fun p => A (p.1,image p.2.1,p.2.2), hA.prim.comp
      (Primrec.fst.pair ((image_pr.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd))),
    ?_, ?_⟩
  · intro e i n hv
    have hb := hA.sound e (image i) n hv
    rw [image_eq] at hb
    exact hb
  · intro e i
    have hb := hA.conv e (image i)
    rw [image_eq] at hb
    exact hb

private theorem zero_on_axis {f : ℕ → Pt → ℝ} (hf : Evaluable f) :
    Evaluable (fun e p => if p 1 = 0 then 0 else f e p) := by
  obtain ⟨A,hA⟩ := hf
  let pos (i : ℕ) := ltQ (natQ 0) (absQ (unpack i).2)
  have hp : PrimrecPred pos :=
    ltQ_pr.comp (.const _) (absQ_pr.comp (Primrec.snd.comp unpack_pr))
  have he (i : ℕ) : pos i ↔ pt i 1 ≠ 0 := by simp [pos,ltQ_iff]
  let B : Evaluation := fun p => if pos p.2.1 then A p else Box.pt (natQ 0)
  have hb : Primrec B := Primrec.ite (hp.comp (Primrec.fst.comp .snd)) hA.prim (.const _)
  refine ⟨B,hb,?_,?_⟩
  · intro e i n hv
    by_cases hi : pt i 1 = 0
    · simpa only [B,he,hi,ne_eq,not_true_eq_false,ite_false,ite_true,nat_val,Nat.cast_zero]
        using Box.pt_contains (natQ 0)
    · simp only [B,he,hi,ne_eq,not_false_eq_true,ite_true,ite_false] at hv ⊢
      exact hA.sound _ _ _ hv
  · intro e i
    by_cases hi : pt i 1 = 0
    · simpa only [B,he,hi,ne_eq,not_true_eq_false,ite_false,ite_true,nat_val,Nat.cast_zero]
        using Box.const_converges (l := atTop (α := ℕ)) (natQ 0)
    · simpa only [B,he,hi,ne_eq,not_false_eq_true,ite_true,ite_false] using hA.conv e i

private theorem damp {f : ℕ → Pt → ℝ} (hf : Evaluable f) :
    Evaluable (fun e p => d (f e p)) :=
  hf.exp.neg.exp

private theorem angle_eval {U : ℕ → ℕ → Prop} {H : Escape.Formula} (h : BandScore U H) :
    Evaluable (fun e p => Cutoff.Q (H e) (coords.symm p)) := by
  have hq : Evaluable (fun _ p => slope (coords.symm p)) := Evaluable.rational slopeQ_pr slopeQ_eq
  have hw := (damp (hq.mul hq)).mul (chi (gap_eval h))
  simp only [Cutoff.Q]
  apply zero_on_axis
  simpa only [gap,slope,T,sq] using hw

private theorem sine_eval {f : ℕ → Pt → ℝ} (hf : Evaluable f) :
    Evaluable (fun e p => Real.sin (f e p)) := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨_, Box.sin_pr.comp hA.prim (Primrec.snd.comp .snd), ?_,
    fun e i => (hA.conv e i).sin tendsto_id⟩
  intro e i n hv
  apply Box.Contains.sin _ hv
  apply hA.sound
  simp only [Box.Valid,Box.sin,Bool.and_eq_true] at hv
  exact hv.1

end Sample

variable {U : ℕ → ℕ → Prop} {H : Escape.Formula}

theorem coeff_evaluates (h : BandScore U H) :
    ∃ A, Evaluates A (fun e p => Cutoff.coeff (H e) (coords.symm p)) := by
  have ht : Evaluable (fun _ p => T (coords.symm p)) :=
    Evaluable.rational Sample.radiusQ_pr Sample.radiusQ_eq
  have hs := Sample.sine_eval ht
  have hw := ((Sample.damp ht).mul ((hs.mul hs).add (Sample.angle_eval h))).zero_at_origin
  simpa only [Evaluable,Cutoff.coeff,T,sq,map_eq_zero_iff _ coords.symm.injective] using hw

theorem field_evaluates (h : BandScore U H) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (j : Fin 2) :
    ∃ A, Evaluates A (fun e p => coords (Cutoff.field σ (H e) (coords.symm p)) j) := by
  have hc : Evaluable (fun e p => Cutoff.coeff (H e) (coords.symm p)) := coeff_evaluates h
  have h₁ : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  have hsign : Evaluable (fun _ _ => σ) := by
    rcases hσ with rfl|rfl
    · exact h₁
    · exact h₁.neg
  have hr := hsign.mul hc
  have hx := Evaluable.coord 0
  have hy := Evaluable.coord 1
  fin_cases j
  · change Evaluable (fun e p => (Cutoff.field σ (H e) (coords.symm p)).re)
    simp only [Cutoff.field,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_add,one_mul]
    exact (hr.mul hx).sub hy
  · change Evaluable (fun e p => (Cutoff.field σ (H e) (coords.symm p)).im)
    simp only [Cutoff.field,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_add,one_mul]
    exact (hr.mul hy).add hx

end Plane.Gate
