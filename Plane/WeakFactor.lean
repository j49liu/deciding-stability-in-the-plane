import Plane.WeakChange

/-!
# Cancellation of a Taylor row

Retain a factor of y in the remainder. This makes the equation for
the correction b simply b'(y) = R(0,y), even for the first step.
-/
noncomputable section
namespace Plane.Weak
open Filter Topology Real

def model (g : ℝ → ℝ) (j : ℕ) (R : P → ℝ) (z : P) :=
  g z.1 + z.1^j * z.2 * R z

variable {g b : ℝ → ℝ} {R : P → ℝ}

theorem model_analytic (hg : AnalyticAt ℝ g 0) (hr : AnalyticAt ℝ R 0) (j : ℕ) :
    AnalyticAt ℝ (model g j R) 0 :=
  (hg.comp_of_eq analyticAt_fst rfl).add
    (((analyticAt_fst.fun_pow j).fun_mul analyticAt_snd).fun_mul hr)

theorem correction (hr : AnalyticAt ℝ R 0) :
    ∃ b : ℝ → ℝ, AnalyticAt ℝ b 0 ∧ b 0 = 0 ∧
      ∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt b (R (0,y)) y :=
  primitive (hr.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)

theorem shift_order (hg : AnalyticAt ℝ g 0) (hb : AnalyticAt ℝ b 0) (hz : b 0 = 0) (j : ℕ) :
    ∃ D : P → ℝ, AnalyticAt ℝ D 0 ∧ ∀ᶠ z in 𝓝 (0:P),
      g (change j b z).1 = g z.1 + z.1^(j+1) * z.2 * D z := by
  obtain ⟨B,hB,hb'⟩ := factor hb hz
  obtain ⟨E,hE,hExp⟩ := factor (a := fun t => exp t - 1)
    (analyticAt_rexp.sub analyticAt_const) (by simp)
  obtain ⟨Q,hQ,hq⟩ := difference hg
  let T (z : P) := z.1^j * b z.2
  let u (z : P) := z.1 * (exp (T z) - 1)
  have hT : AnalyticAt ℝ T 0 :=
    (analyticAt_fst.fun_pow j).fun_mul (hb.comp_of_eq analyticAt_snd rfl)
  have ht : T 0 = 0 := by simp [T,hz]
  have hu : AnalyticAt ℝ u 0 := analyticAt_fst.fun_mul (hT.rexp.sub analyticAt_const)
  have hp : AnalyticAt ℝ (fun z : P => (z.1,u z)) 0 := analyticAt_fst.prod hu
  have hp₀ : ((0:P).1,u 0) = (0:P) := by simp [u]
  refine ⟨fun z => B z.2 * E (T z) * Q (z.1,u z),
    ((hB.comp_of_eq analyticAt_snd rfl).fun_mul (hE.comp_of_eq hT ht)).fun_mul
      (hQ.comp_of_eq hp hp₀),?_⟩
  have tt : Tendsto T (𝓝 0) (𝓝 0) := by simpa only [ht] using hT.continuousAt.tendsto
  have tp : Tendsto (fun z : P => (z.1,u z)) (𝓝 0) (𝓝 0) := by
    simpa only [hp₀] using hp.continuousAt.tendsto
  have ty : Tendsto (fun z : P => z.2) (𝓝 0) (𝓝 0) := continuousAt_snd.tendsto
  filter_upwards [ty.eventually hb',tt.eventually hExp,tp.eventually hq] with z hy he hd
  have hx : (change j b z).1 = z.1 + u z := by
    change z.1 * exp (T z) = _
    unfold u
    ring
  have hw : u z = z.1^(j+1) * z.2 * (B z.2 * E (T z)) := by
    unfold u
    rw [he,show T z = z.1^j * (z.2 * B z.2) by unfold T; rw [hy],pow_succ]
    ring
  change g (z.1+u z) = g z.1 + u z * Q (z.1,u z) at hd
  rw [hx,hd]
  conv_lhs => rhs; lhs; rw [hw]
  ring

private theorem scaled_model (hg : AnalyticAt ℝ g 0) (h₀ : g 0 = 0)
    (hr : AnalyticAt ℝ R 0) (j : ℕ) :
    ∃ S : P → ℝ, AnalyticAt ℝ S 0 ∧
      ∀ᶠ z in 𝓝 (0:P), (j:ℝ) * model g j R z = z.1 * S z := by
  cases j with
  | zero =>
    exact ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun z => by simp⟩
  | succ n =>
    obtain ⟨G,hG,he⟩ := factor hg h₀
    refine ⟨fun z => ((n+1:ℕ):ℝ) * model G n R z,analyticAt_const.fun_mul (model_analytic hG hr n),?_⟩
    have ht : Tendsto (fun z : P => z.1) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
    filter_upwards [ht.eventually he] with z hz
    rw [model,model,hz,pow_succ]
    ring

theorem cancel_row (hg : AnalyticAt ℝ g 0) (h₀ : g 0 = 0) (hr : AnalyticAt ℝ R 0)
    (hb : AnalyticAt ℝ b 0) (hz : b 0 = 0)
    (hd : ∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt b (R (0,y)) y) (j : ℕ) :
    ∃ Q : P → ℝ, AnalyticAt ℝ Q 0 ∧ ∀ᶠ z in 𝓝 (0:P),
      rate j b (model g j R) z = g (change j b z).1 + z.1^(j+1) * z.2 * Q z := by
  obtain ⟨B,hB,hb'⟩ := factor hb hz
  obtain ⟨S,hS,hs⟩ := scaled_model hg h₀ hr j
  obtain ⟨D,hD,hd'⟩ := shift_order hg hb hz j
  obtain ⟨W,hW,hw⟩ := split_x hr
  refine ⟨fun z => W z + B z.2 * S z - D z,
    (hW.add ((hB.comp_of_eq analyticAt_snd rfl).fun_mul hS)).sub hD,?_⟩
  have ty : Tendsto (fun z : P => z.2) (𝓝 0) (𝓝 0) := continuousAt_snd.tendsto
  filter_upwards [ty.eventually hb',ty.eventually hd,hs,hd',hw] with z he hv h₁ h₂ h₃
  rw [rate,h₂,hv.deriv,show (j:ℝ) * b z.2 * model g j R z = b z.2 * (z.1*S z) by
    rw [← h₁]; ring]
  rw [model,he,h₃,pow_succ]
  ring

end Plane.Weak
