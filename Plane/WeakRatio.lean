import Plane.WeakImplicit

/-!
# The analytic correction to the additive clock

With v = X⁻ᵏ the singular factor v multiplies a perturbation of
order k+1. Their product still vanishes at the origin. We divide out
one power of X explicitly before applying the inverse coordinate map.
-/
noncomputable section
namespace Plane.Weak
open Filter Topology

def normal (g : ℝ → ℝ) (k : ℕ) (R : P → ℝ) (z : P) :=
  g z.1 + z.1^(2*k+1) * R z

def slope (k : ℕ) (γ : ℝ) (M : P → ℝ) (w : P) :=
  pole k w.1 + γ + w.1 * M w

variable {k : ℕ} {g a h : ℝ → ℝ} {R : P → ℝ}

theorem ratio (hk : 0 < k) (ha : AnalyticAt ℝ a 0) (ha₀ : 0 < a 0)
    (hg : ∀ᶠ x in 𝓝 (0:ℝ), g x = x^k * a x) (hr : AnalyticAt ℝ R 0)
    (hh : AnalyticAt ℝ h 0) (hh₀ : 0 < h 0) (γ : ℝ) :
    ∃ D : P → ℝ, AnalyticAt ℝ D 0 ∧ ∀ᶠ z in 𝓝 (0:P), z.1 ≠ 0 →
      (pole k (coord k h z.1) + γ + coord k h z.1 * D z) * normal g k R z =
        (pole k (coord k h z.1) + γ) * g z.1 := by
  let S (z : P) := a z.1 + z.1^(k+1) * R z
  have hs : AnalyticAt ℝ S 0 :=
    (ha.comp_of_eq analyticAt_fst rfl).add ((analyticAt_fst.fun_pow _).fun_mul hr)
  have hs₀ : S 0 ≠ 0 := by simp [S,ha₀.ne']
  let D (z : P) := -(h z.1 + γ * z.1^k) * R z / (unit k h z.1 * S z)
  have hd : AnalyticAt ℝ D 0 :=
    (((hh.comp_of_eq analyticAt_fst rfl).add
      (analyticAt_const.fun_mul (analyticAt_fst.fun_pow _))).neg.fun_mul hr).div
      (((unit_analytic hh hh₀ k).comp_of_eq analyticAt_fst rfl).fun_mul hs)
      (mul_ne_zero (unit_pos _ _ _).ne' hs₀)
  have ht : Tendsto (fun z : P => z.1) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  refine ⟨D,hd,?_⟩
  filter_upwards [ht.eventually hg,ht.eventually (hh.continuousAt.eventually
    (lt_mem_nhds hh₀)),hs.continuousAt.eventually_ne hs₀] with z he hp hn hx
  have hu := (unit_pos k h z.1).ne'
  have hf : normal g k R z = z.1^k * S z := by
    rw [normal,he,show 2*k+1 = k+(k+1) by omega,pow_add]
    unfold S
    ring
  rw [pole_coord hk hp,hf,he]
  unfold D coord
  field_simp
  unfold S
  rw [pow_succ]
  ring

theorem scale (hk : 0 < k) (ha : AnalyticAt ℝ a 0) (ha₀ : 0 < a 0)
    (hg : ∀ᶠ x in 𝓝 (0:ℝ), g x = x^k * a x) (hr : AnalyticAt ℝ R 0) :
    ∃ (X : ℝ → ℝ) (γ : ℝ) (D : P → ℝ), AnalyticAt ℝ X 0 ∧ X 0 = 0 ∧
      0 < deriv X 0 ∧ (∀ x, 0 < X x ↔ 0 < x) ∧ AnalyticAt ℝ D 0 ∧
      ∀ᶠ z in 𝓝 (0:P), 0 < z.1 →
        (k:ℝ) * deriv X z.1 * (pole k (X z.1) + γ + X z.1 * D z) *
          (z.1 * normal g k R z) = X z.1 := by
  obtain ⟨u,c,hu,h₀,hc⟩ := clock hk ha ha₀ hg
  have hp : 0 < u 0 := by rw [h₀]; positivity
  obtain ⟨D,hD,hd⟩ := ratio hk ha ha₀ hg hr hu hp c
  have hX := coord_analytic hu hp k
  have hs (x : ℝ) : 0 < coord k u x ↔ 0 < x := mul_pos_iff_of_pos_right (unit_pos _ _ _)
  refine ⟨coord k u,c,D,hX,coord_zero _ _,coord_deriv hu hp k,hs,hD,?_⟩
  have ht : Tendsto (fun z : P => z.1) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  filter_upwards [hd,ht.eventually hg,ht.eventually hc,
    ht.eventually hX.eventually_analyticAt,ht.eventually (ha.continuousAt.eventually_ne ha₀.ne')]
    with z hv he hq hX' hne hx
  have hgn : g z.1 ≠ 0 := he.symm ▸ mul_ne_zero (pow_ne_zero _ hx.ne') hne
  have hw := clock_rate hk hx.ne' hgn ((hs _).mpr hx).ne' hX'.differentiableAt (hq hx.ne')
  linear_combination hw + (k:ℝ) * deriv (coord k u) z.1 * z.1 * hv hx.ne'

end Plane.Weak
