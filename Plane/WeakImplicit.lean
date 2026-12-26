import Plane.WeakPrimitivePole

/-!
# The implicit coordinate of the weak edge

Exponentiation gives a positive unit for the new coordinate. In that
coordinate the singular primitive is v + γ log v with v = X⁻ᵏ.
-/
noncomputable section
namespace Plane.Weak
open Filter Topology Real

variable {A h g a : ℝ → ℝ} {k : ℕ} {γ : ℝ}

theorem implicit (hk : 0 < k) (ha : AnalyticAt ℝ A 0) (hp : 0 < A 0) (γ : ℝ) :
    ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ h 0 = A 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), h x + γ * x^k * log (h x) = A x := by
  let F (p : P) := p.2 + γ * p.1^k * log p.2 - A p.1
  have hF : AnalyticAt ℝ F (0,A 0) :=
    (analyticAt_snd.add ((analyticAt_const.fun_mul (analyticAt_fst.fun_pow _)).fun_mul
      ((analyticAt_log hp).comp_of_eq analyticAt_snd rfl))).sub
      (ha.comp_of_eq analyticAt_fst rfl)
  have hz : F (0,A 0) = 0 := by simp [F,zero_pow hk.ne']
  have hd : HasDerivAt (fun u => F (0,u)) 1 (A 0) := by
    simpa [F,zero_pow hk.ne'] using (hasDerivAt_id' (A 0)).sub_const (A 0)
  obtain ⟨u,hu,h₀,he⟩ := Hit.implicit_root hF hz hd one_ne_zero
  have ht : Tendsto (fun x => (x,u x)) (𝓝 0) (𝓝 (0,A 0)) :=
    tendsto_id.prodMk_nhds (by simpa only [h₀] using hu.continuousAt.tendsto)
  exact ⟨u,hu,h₀,(ht.eventually he).mono fun _ hx => sub_eq_zero.mp (hx.mpr rfl)⟩

def unit (k : ℕ) (h : ℝ → ℝ) (x : ℝ) := exp (-log (h x) / (k:ℝ))
def coord (k : ℕ) (h : ℝ → ℝ) (x : ℝ) := x * unit k h x
def pole (k : ℕ) (u : ℝ) := (u^k)⁻¹

theorem unit_pos (k : ℕ) (h : ℝ → ℝ) (x : ℝ) : 0 < unit k h x := exp_pos _

theorem unit_analytic (ha : AnalyticAt ℝ h 0) (hp : 0 < h 0) (k : ℕ) :
    AnalyticAt ℝ (unit k h) 0 := ((ha.log hp).neg.div_const).rexp

theorem coord_analytic (ha : AnalyticAt ℝ h 0) (hp : 0 < h 0) (k : ℕ) :
    AnalyticAt ℝ (coord k h) 0 := analyticAt_id.fun_mul (unit_analytic ha hp k)

@[simp] theorem coord_zero (k : ℕ) (h : ℝ → ℝ) : coord k h 0 = 0 := zero_mul _

theorem coord_deriv (ha : AnalyticAt ℝ h 0) (hp : 0 < h 0) (k : ℕ) :
    0 < deriv (coord k h) 0 := by
  have hd := (hasDerivAt_id' (0:ℝ)).fun_mul (unit_analytic ha hp k).differentiableAt.hasDerivAt
  unfold coord
  rw [hd.deriv,zero_mul,one_mul,add_zero]
  exact unit_pos ..

theorem pole_coord (hk : 0 < k) {x : ℝ} (hp : 0 < h x) :
    pole k (coord k h x) = h x / x^k := by
  unfold pole coord unit
  rw [mul_pow,← exp_nat_mul,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),exp_neg,exp_log hp]
  simp [div_eq_mul_inv]

theorem clock_formula (hk : 0 < k) {x : ℝ} (hx : x ≠ 0) (hp : 0 < h x)
    (he : h x + γ * x^k * log (h x) = A x) :
    pole k (coord k h x) + γ * log (pole k (coord k h x)) =
      A x / x^k + (-γ * k) * log x := by
  rw [pole_coord hk hp,log_div hp.ne' (pow_ne_zero _ hx),log_pow,← he]
  field_simp
  ring

theorem clock (hk : 0 < k) (ha : AnalyticAt ℝ a 0) (ha₀ : 0 < a 0)
    (hg : ∀ᶠ x in 𝓝 (0:ℝ), g x = x^k * a x) :
    ∃ (h : ℝ → ℝ) (γ : ℝ), AnalyticAt ℝ h 0 ∧ h 0 = 1 / ((k:ℝ) * a 0) ∧
      ∀ᶠ x in 𝓝 (0:ℝ), x ≠ 0 →
        HasDerivAt (fun t => pole k (coord k h t) + γ * log (pole k (coord k h t)))
          (-1 / (x * g x)) x := by
  obtain ⟨U,b,hU,h₀,hd⟩ := antiderivative hk ha ha₀ hg
  let c := -b / (k:ℝ)
  obtain ⟨u,hu,hz,he⟩ := implicit hk hU (by rw [h₀]; positivity) c
  have hp : 0 < u 0 := by rw [hz,h₀]; positivity
  have hh := hu.continuousAt.eventually (lt_mem_nhds hp)
  refine ⟨u,c,hu,hz.trans h₀,?_⟩
  filter_upwards [hd,he.eventually_nhds,hh.eventually_nhds] with x hx hq hr hne
  apply (hx hne).congr_of_eventuallyEq
  filter_upwards [hq,hr,eventually_ne_nhds hne] with t ht ht' hn
  have hc : -c * (k:ℝ) = b := by unfold c; field_simp
  simpa only [hc] using clock_formula (A := U) (h := u) hk hn ht' ht

theorem clock_rate {X : ℝ → ℝ} {x : ℝ} (hk : 0 < k)
    (hx : x ≠ 0) (hg : g x ≠ 0) (hp : X x ≠ 0) (hd : DifferentiableAt ℝ X x)
    (hc : HasDerivAt (fun t => pole k (X t) + γ * log (pole k (X t))) (-1 / (x*g x)) x) :
    (k:ℝ) * deriv X x * (pole k (X x) + γ) * (x*g x) = X x := by
  have hh := (hd.hasDerivAt.fun_pow k).inv (pow_ne_zero k hp)
  have he := hc.unique (hh.add ((hh.log (inv_ne_zero (pow_ne_zero k hp))).const_mul γ))
  have hpow : X x^(k-1) = X x^k / X x := by
    rw [eq_div_iff hp,← pow_succ,Nat.sub_add_cancel hk]
  unfold pole
  simp only [Pi.inv_apply,hpow] at he
  field_simp at he ⊢
  linear_combination he

end Plane.Weak
