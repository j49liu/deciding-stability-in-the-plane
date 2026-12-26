import Plane.BlowupJetRat

/-! # Deciding rationality on names for algebraic numbers -/
noncomputable section
namespace Plane.BlowupJet.Eigen
open Focal.Exact Euler

variable {α : Type} [Primcodable α] {f g : α → ℝ}
abbrev Value (f : α → ℝ) := algebraicNames.Known f

theorem algebraic (hf : Value f) (i : α) : IsAlgebraic ℚ (f i) := by
  obtain ⟨u,_,hu⟩ := hf
  exact (algebraic_range _).mp ⟨u i,hu i⟩

theorem ne_re (hf : Value f) (hg : Value g) : REPred (fun i => f i ≠ g i) :=
  (either (hf.lt_re hg) (hg.lt_re hf)).of_eq fun _ => ne_iff_lt_or_gt.symm

theorem integer_known {z : α → ZCode} (hz : Primrec z) :
    Value (fun i => (integer (z i):ℝ)) := by
  simpa [integer] using (Known.nat algebraicNames (Primrec.fst.comp hz)).sub
    (Known.nat _ (Primrec.snd.comp hz))

theorem monic_known {l : α → List ZCode} (hl : Primrec l) (hf : Value f) :
    Value (fun i => monicValue (l i) (f i)) := by
  unfold monicValue
  have hn := Primrec.list_length.comp hl
  apply (hf.pow hn).add
  apply Known.sum hn
  exact (integer_known ((Primrec.list_getD (0,0)).comp (hl.comp .fst) .snd)).mul
    ((hf.comp .fst).pow .snd)

theorem integral_re (hf : Value f) : REPred (fun i => IsIntegral ℤ (f i)) := by
  simp only [integral_iff]
  apply enum_exists
  exact (monic_known .snd (hf.comp .fst)).eq_re (Known.zero _)

theorem irrational_re (hf : Value f) : REPred (fun i => Irrational (f i)) := by
  have he : ∀ i, Irrational (f i) ↔ _ := fun i => irrational_iff (algebraic hf i)
  simp only [he]
  apply enum_exists
  apply enum_exists
  have hm := integer_known (Primrec.snd.comp (Primrec.fst (α := α × ZCode) (β := ZCode)))
  have hk := integer_known (Primrec.snd (α := α × ZCode) (β := ZCode))
  have hu := hm.mul (hf.comp (Primrec.fst.comp .fst))
  exact both (integral_re hu) (both (hk.lt_re hu) (hu.lt_re (hk.add (Known.one _))))

theorem rational_re (hf : Value f) : REPred (fun i => ¬ Irrational (f i)) := by
  simp only [rational_iff]
  apply enum_exists
  apply enum_exists
  have hm := integer_known (Primrec.snd.comp (Primrec.fst (α := α × ZCode) (β := ZCode)))
  have hk := integer_known (Primrec.snd (α := α × ZCode) (β := ZCode))
  exact both (ne_re hm (Known.zero _)) (((hf.comp (Primrec.fst.comp .fst)).mul hm).eq_re hk)

open Classical in
theorem decidable_irrational :
    ComputablePred (fun n => Irrational (algebraicNames.val n)) :=
  ComputablePred.computable_iff_re_compl_re.mpr
    ⟨irrational_re (Known.code _ .id),rational_re (Known.code _ .id)⟩

end Plane.BlowupJet.Eigen
