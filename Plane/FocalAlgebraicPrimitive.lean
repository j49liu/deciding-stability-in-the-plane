import Plane.FocalAlgebraicRoot

/-! # One primitive element for three algebraic reals -/
noncomputable section
namespace Plane.Focal.Alg
open Polynomial Set IntermediateField

/-- The generator can be translated to the positive half-line. -/
theorem primitive {x y z : ℝ}
    (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) (hz : IsIntegral ℚ z) :
    ∃ t : ℝ, 0 < t ∧ IsIntegral ℚ t ∧
      (∃ u, atR u t = x) ∧ (∃ v, atR v t = y) ∧ (∃ w, atR w t = z) := by
  let S : Set ℝ := {x,y,z}
  let K := IntermediateField.adjoin ℚ S
  have : Finite S := by unfold S; infer_instance
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin (S := S) (by
    intro a ha
    simp [S] at ha
    rcases ha with rfl | rfl | rfl <;> assumption)
  obtain ⟨α,hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨n,hn⟩ := exists_nat_gt (-(K.val α))
  let β : K := α + n
  have hβ : ℚ⟮β⟯ = ⊤ := by
    apply top_unique
    rw [← hα,adjoin_simple_le_iff]
    have hb := (ℚ⟮β⟯).sub_mem (mem_adjoin_simple_self ℚ β) ((ℚ⟮β⟯).natCast_mem n)
    simpa [β] using hb
  have hi := IsIntegral.of_finite ℚ β
  have hr {a : ℝ} (ha : a ∈ S) : ∃ u, atR u (K.val β) = a := by
    let b : K := ⟨a,subset_adjoin ℚ S ha⟩
    have hb : b ∈ (ℚ⟮β⟯).toSubalgebra := by rw [hβ]; exact show b ∈ (⊤ : IntermediateField ℚ K) from trivial
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hb
    obtain ⟨p,hp⟩ := hb
    obtain ⟨u,hu⟩ := poly_surj p
    change aeval β p = b at hp
    exact ⟨u,by rw [atR,hu,aeval_algHom_apply,hp];rfl⟩
  refine ⟨K.val β,?_,hi.map K.val,hr (by simp [S]),hr (by simp [S]),hr (by simp [S])⟩
  rw [show K.val β = K.val α+n by simp [β]]
  linarith

end Plane.Focal.Alg
