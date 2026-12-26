import Plane.Search

/-! # Reductions that ask at most one question on a valid input

An ordinary partial recursive computation first returns 0, 1, or 2.
The first two outputs are final answers. Output 2 requests the
complement of the oracle bit at a computably chosen valid index.
-/

noncomputable section
namespace Plane.Search
open Rates

def OneQueryOn (D P Q : ℕ → Prop) (index : ℕ → ℕ) :=
  Computable index ∧ (∀ e, D e → D (index e)) ∧
    ∃ plan : ℕ → Part ℕ, Partrec plan ∧ ∀ e, D e →
      bit P e ∈ plan e ∨ (2 ∈ plan e ∧ (P e ↔ ¬ Q (index e)))

namespace OneQueryOn
variable {D P Q M : ℕ → Prop} {index : ℕ → ℕ}

theorem branch (hi : Computable index) (hv : ∀ e, D e → D (index e))
    (hm : DecidesOn D M) (hd : DecidesOn (fun e => D e ∧ ¬ M e) P)
    (h : ∀ e, D e → M e → (P e ↔ ¬ Q (index e))) : OneQueryOn D P Q index := by
  obtain ⟨m,hm,hm'⟩ := hm
  obtain ⟨d,hd,hd'⟩ := hd
  have hc : ComputablePred (fun z : ℕ × ℕ => z.2 = 1) :=
    (Primrec.eq.comp .snd (.const 1)).computablePred
  have ht := (Partrec.cond hc.decide (Computable.const (2:ℕ)).partrec (hd.comp .fst)).to₂
  refine ⟨hi,hv,_,hm.bind ht,fun e he => ?_⟩
  by_cases hu : M e
  · refine .inr ⟨Part.mem_bind_iff.mpr ⟨_,hm' e he,?_⟩,h e he hu⟩
    simp [bit,hu]
  refine .inl (Part.mem_bind_iff.mpr ⟨_,hm' e he,?_⟩)
  simpa [bit,hu] using hd' e ⟨he,hu⟩

/-- Substituting a decision procedure for the one possible query
gives a decision procedure on the original promise domain. -/
theorem decides (h : OneQueryOn D P Q index) (hq : DecidesOn D Q) : DecidesOn D P := by
  obtain ⟨hi,hv,plan,hp,hp'⟩ := h
  obtain ⟨q,hq,hq'⟩ := hq
  have hc : ComputablePred (fun z : ℕ × ℕ => z.2 = 2) :=
    (Primrec.eq.comp .snd (.const 2)).computablePred
  have hflip : Primrec (fun z : ℕ × ℕ => 1 - z.2) := Primrec.nat_sub.comp (.const 1) .snd
  have hr := (hq.comp hi).map hflip.to_comp.to₂
  have ht := (Partrec.cond hc.decide (hr.comp .fst) Computable.snd.partrec).to₂
  refine ⟨_,hp.bind ht,fun e he => ?_⟩
  rcases hp' e he with h|⟨h,h'⟩
  · refine Part.mem_bind_iff.mpr ⟨_,h,?_⟩
    by_cases hy : P e <;> simp [bit,hy]
  refine Part.mem_bind_iff.mpr ⟨_,h,?_⟩
  have hu := Part.eq_some_iff.mpr (hq' _ (hv e he))
  by_cases hy : Q (index e) <;> simp [hu,bit,h',hy]

private def finish (v : ℕ × ℕ) := if v.2 = 2 then 1 - v.1 else v.2

private theorem finish_pr : Primrec finish :=
  Primrec.ite (Primrec.eq.comp .snd (.const 2))
    (Primrec.nat_sub.comp (.const 1) .fst) .snd

/-- On a total input space this also gives an oracle algorithm in
the same sense as the other Turing reductions. -/
theorem relative (h : OneQueryOn (fun _ => True) P Q index) : Relative P Q := by
  obtain ⟨hi,_,plan,hp,hp'⟩ := h
  let O : Unit → ℕ → ℕ := fun _ => bit Q
  have hc : Algorithm O (fun _ e => (e,bit Q (index e))) :=
    Algorithm.id.pair (Algorithm.query.comp (.base hi))
  have hf : Primrec (fun z : (ℕ × ℕ) × ℕ => finish (z.1.2,z.2)) :=
    finish_pr.comp ((Primrec.snd.comp .fst).pair .snd)
  apply hc.finish ((hp.comp .fst).map hf.to_comp.to₂)
  intro _ e
  rw [Part.mem_map_iff]
  rcases hp' e trivial with hd|⟨hd,hh⟩
  · exact ⟨_,hd,by by_cases h : P e <;> simp [finish,bit,h]⟩
  exact ⟨_,hd,by by_cases h : Q (index e) <;> simp [finish,bit,h,hh]⟩

end OneQueryOn
end Plane.Search
