import Plane.WeakNormalize

/-!
# Primitives of the singular edge velocity

Solving the Euler equation x A' − k A + b x^k = F by induction
separates the logarithmic term of the primitive from its pole.
-/
noncomputable section
namespace Plane.Weak
open Filter Topology Real

theorem edge_order {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hz : g 0 = 0)
    (hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < g x) :
    ∃ (k : ℕ) (a : ℝ → ℝ), 0 < k ∧ AnalyticAt ℝ a 0 ∧ 0 < a 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), g x = x^k * a x := by
  have hn : ¬ ∀ᶠ x in 𝓝 (0:ℝ), g x = 0 := by
    intro he
    obtain ⟨x,hx,hx'⟩ := (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hx.ne hx'.symm
  obtain ⟨k,a,ha,ha₀,he⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), g x = x^k * a x := by simpa using he
  refine ⟨k,a,Nat.pos_of_ne_zero ?_,ha,?_,hh⟩
  · intro h
    exact ha₀ (by simpa [h,hz] using hh.self_of_nhds.symm)
  by_contra! h
  have ht := ha.continuousAt.eventually (gt_mem_nhds (h.lt_of_ne ha₀))
  obtain ⟨x,hx,⟨he',ha'⟩,hx'⟩ := (hp.and (((hh.and ht).filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin)).exists
  rw [he'] at hx
  exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (le_of_lt hx') k) ha'.le)

theorem euler {F : ℝ → ℝ} (hf : AnalyticAt ℝ F 0) (k : ℕ) :
    ∃ (A : ℝ → ℝ) (b : ℝ), AnalyticAt ℝ A 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), x * deriv A x - (k:ℝ) * A x + b * x^k = F x := by
  induction k generalizing F with
  | zero =>
    obtain ⟨Q,hQ,he⟩ := factor (a := fun x => F x - F 0)
      (hf.sub analyticAt_const) (sub_self _)
    obtain ⟨A,hA,_,hd⟩ := primitive hQ
    refine ⟨A,F 0,hA,?_⟩
    filter_upwards [he,hd] with x hx ht
    rw [ht.deriv,← hx]
    simp
  | succ n ih =>
    obtain ⟨Q,hQ,he⟩ := factor (a := fun x => F x - F 0)
      (hf.sub analyticAt_const) (sub_self _)
    obtain ⟨B,b,hB,hb⟩ := ih hQ
    let c := F 0 / ((n+1:ℕ):ℝ)
    refine ⟨fun x => x * B x - c,b,
      (analyticAt_id.fun_mul hB).sub analyticAt_const,?_⟩
    filter_upwards [he,hb,hB.eventually_analyticAt] with x hx hv ht
    have hd := ((hasDerivAt_id' x).fun_mul ht.differentiableAt.hasDerivAt).sub_const c
    have hc : ((n+1:ℕ):ℝ) * c = F 0 := mul_div_cancel₀ _ (by positivity)
    rw [hd.deriv,pow_succ]
    calc
      _ = ((n+1:ℕ):ℝ) * c + x * (x * deriv B x - (n:ℝ) * B x + b * x^n) := by
        push_cast
        ring
      _ = F x := by rw [hc,hv,← hx]; ring

variable {g a A : ℝ → ℝ} {k : ℕ} {b : ℝ}

theorem antiderivative (hk : 0 < k) (ha : AnalyticAt ℝ a 0) (ha₀ : 0 < a 0)
    (hg : ∀ᶠ x in 𝓝 (0:ℝ), g x = x^k * a x) :
    ∃ (A : ℝ → ℝ) (b : ℝ), AnalyticAt ℝ A 0 ∧ A 0 = 1 / ((k:ℝ) * a 0) ∧
      ∀ᶠ x in 𝓝 (0:ℝ), x ≠ 0 →
        HasDerivAt (fun t => A t / t^k + b * log t) (-1 / (x * g x)) x := by
  obtain ⟨U,c,hU,he⟩ := euler (F := fun x => -(a x)⁻¹) (ha.inv ha₀.ne').neg k
  have h₀ : (k:ℝ) ≠ 0 := by positivity
  refine ⟨U,c,hU,?_,?_⟩
  · have hz := he.self_of_nhds
    simp only [zero_mul,zero_pow hk.ne',mul_zero,add_zero,zero_sub,neg_inj] at hz
    rw [eq_div_iff (by positivity : (k:ℝ) * a 0 ≠ 0),mul_comm, mul_assoc,
      mul_comm (a 0),← mul_assoc,hz,inv_mul_cancel₀ ha₀.ne']
  filter_upwards [he,hU.eventually_analyticAt,hg,ha.continuousAt.eventually_ne ha₀.ne']
    with x hv hd hq hx hx'
  have ht := (hd.differentiableAt.hasDerivAt.div
    ((hasDerivAt_id' x).fun_pow k) (pow_ne_zero k hx')).add ((Real.hasDerivAt_log hx').const_mul c)
  convert ht using 1
  simp only [mul_one]
  have hp : x^(k-1) = x^k / x := by rw [eq_div_iff hx',← pow_succ,Nat.sub_add_cancel hk]
  rw [hq,hp]
  field_simp at hv ⊢
  linear_combination -hv

end Plane.Weak
