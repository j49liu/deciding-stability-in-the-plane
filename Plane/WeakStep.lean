import Plane.WeakFactor

/-!
# Reexpressing the logarithmic velocity after a change of coordinate

The change is tangent to the identity. Its first coordinate is a
positive analytic unit times x, so powers of x remain divisible by
the same power of the new coordinate.
-/
noncomputable section
namespace Plane.Weak
open Filter Topology Real

variable {g b : ℝ → ℝ} {R : P → ℝ}

theorem chart (hb : AnalyticAt ℝ b 0) (hz : b 0 = 0) (j : ℕ) :
    ∃ e : OpenPartialHomeomorph P P, (⇑e) = change j b ∧ 0 ∈ e.source ∧
      AnalyticAt ℝ e.symm 0 := by
  have ht : HasStrictFDerivAt (change j b) identity 0 :=
    change_tangent hb hz j ▸ (change_analytic hb j).hasStrictFDerivAt
  let e := ht.toOpenPartialHomeomorph (change j b)
  have hs : 0 ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  have ha : AnalyticAt ℝ e 0 := change_analytic hb j
  have he : fderiv ℝ e 0 = identity := change_tangent hb hz j
  have h₀ : e 0 = 0 := by change change j b 0 = 0; simp [change]
  have hh := e.analyticAt_symm' hs ha he
  exact ⟨e,rfl,hs,by rwa [h₀] at hh⟩

theorem step (hg : AnalyticAt ℝ g 0) (h₀ : g 0 = 0) (hr : AnalyticAt ℝ R 0) (j : ℕ) :
    ∃ (b : ℝ → ℝ) (e : OpenPartialHomeomorph P P) (Q : P → ℝ),
      AnalyticAt ℝ b 0 ∧ b 0 = 0 ∧ (∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt b (R (0,y)) y) ∧
      (⇑e) = change j b ∧ AnalyticAt ℝ Q 0 ∧ Conjugates (model g j R) (model g (j+1) Q) e := by
  obtain ⟨b,hb,hz,hd⟩ := correction hr
  obtain ⟨D,hD,hh⟩ := cancel_row hg h₀ hr hb hz hd j
  obtain ⟨e,he,hs,hi⟩ := chart hb hz j
  have he₀ : e 0 = 0 := by rw [he]; simp [change]
  have hi₀ : e.symm 0 = 0 := by
    calc
      _ = e.symm (e 0) := congrArg e.symm he₀.symm
      _ = 0 := e.left_inv hs
  let U (z : P) := exp (z.1^j * b z.2)
  have hu : AnalyticAt ℝ U 0 :=
    ((analyticAt_fst.fun_pow j).fun_mul (hb.comp_of_eq analyticAt_snd rfl)).rexp
  let Q (w : P) := D (e.symm w) / U (e.symm w)^(j+1)
  have hQ : AnalyticAt ℝ Q 0 :=
    (hD.comp_of_eq hi hi₀).div ((hu.comp_of_eq hi hi₀).fun_pow _)
      (pow_ne_zero _ (Real.exp_ne_zero _))
  refine ⟨b,e,Q,hb,hz,hd,he,hQ,hs,he.symm ▸ change_analytic hb j,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [he,change_tangent hb hz j]
  · intro y
    rw [he]
    simp [change]
  · intro x
    rw [he]
    simp [change,hz]
  · intro z
    rw [he]
    rfl
  · intro z
    rw [he]
    exact mul_pos_iff_of_pos_right (exp_pos _)
  filter_upwards [hh,change_push hb j (model g j R),e.open_source.eventually_mem hs]
    with z hrow hder hz'
  have hq : Q (e z) = D z / U z ^ (j+1) := by unfold Q; rw [e.left_inv hz']
  have hmodel : rate j b (model g j R) z = model g (j+1) Q (e z) := by
    rw [model,hq,he,hrow]
    change _ = g (change j b z).1 + (z.1 * U z)^(j+1) * z.2 * (D z / U z ^ (j+1))
    rw [mul_pow]
    have hne : U z ≠ 0 := exp_ne_zero _
    field_simp
  rw [he] at hmodel ⊢
  rw [hder,hmodel]
  rfl

end Plane.Weak
