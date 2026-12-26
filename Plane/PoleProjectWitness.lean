import Plane.PoleProjectFiber

/-! # Enumerating algebraic zeros on a nonzero vertical fiber -/
noncomputable section
namespace Plane.Isolates.Level.Project
open Euler
open Focal.Exact (algebraicNames Known algebraic_range)

private theorem in_unit_re {α : Type} [Primcodable α] {f : α → ℝ}
    (hf : algebraicNames.Known f) : REPred (fun a => f a ∈ unit) := by
  have hz := Known.zero (β := α) algebraicNames
  have ho := Known.one (β := α) algebraicNames
  apply (both (either (hz.lt_re hf) (hz.eq_re hf))
    (either (hf.lt_re ho) (hf.eq_re ho))).of_eq
  intro a
  simp only [unit,Set.mem_Icc,le_iff_lt_or_eq]

theorem witness_re : REPred (fun p : Code =>
    ∃ t : ℝ, t ≠ 0 ∧ IsAlgebraic ℚ t ∧ ∃ u ∈ unit, IsAlgebraic ℚ u ∧ run p t u = 0) := by
  let W (p : Code) (k : ℕ × ℕ) :=
    read k.1 ≠ 0 ∧ read k.2 ∈ unit ∧ run p (read k.1) (read k.2) = 0
  have ht := Primrec.snd (α := Code) (β := ℕ × ℕ)
  have hx := Known.code algebraicNames (Primrec.fst.comp ht)
  have hy := Known.code algebraicNames (Primrec.snd.comp ht)
  have hw : REPred (fun a : Code × (ℕ × ℕ) => W a.1 a.2) :=
    both (hx.ne_re (Known.zero _)) (both (in_unit_re hy)
      ((run_known .fst hx hy).eq_re (Known.zero _)))
  apply (enum_exists (P := W) hw).of_eq
  intro p
  constructor
  · rintro ⟨⟨i,j⟩,hi,hj,h⟩
    exact ⟨read i,hi,read_alg i,read j,hj,read_alg j,h⟩
  rintro ⟨t,ht,ha,u,hu,hb,h⟩
  obtain ⟨i,rfl⟩ := (algebraic_range _).mpr ha
  obtain ⟨j,rfl⟩ := (algebraic_range _).mpr hb
  exact ⟨(i,j),ht,hu,h⟩

end Plane.Isolates.Level.Project
