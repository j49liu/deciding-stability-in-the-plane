import Plane.GrowthPreparation

/-!
# Nonzero roots of analytic equations

For an analytic relation D(x,w) regular in w, its nonzero solutions
satisfy a power lower bound in |x|. Preparation reduces this assertion
to a monic polynomial. A vanishing constant coefficient allows us to
cancel w. The first nonzero coefficient has finite order in x.
-/
noncomputable section
namespace Plane.Growth
open Set Filter Topology

theorem scalar {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hne : ¬ ∀ᶠ x in 𝓝 (0:ℝ), f x = 0) :
    ∃ n : ℕ, ∀ᶠ x in 𝓝 (0:ℝ), |x|^n ≤ |f x| := by
  obtain ⟨n,g,hg,hg₀,h⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have hu : ∀ᶠ x in 𝓝 (0:ℝ), |x| < |g x| :=
    (continuousAt_id.abs.tendsto.eventually_lt hg.continuousAt.abs.tendsto
      (by simpa using abs_pos.mpr hg₀))
  refine ⟨n+1,?_⟩
  filter_upwards [h,hu] with x hx hx'
  rw [hx,sub_zero,smul_eq_mul,abs_mul,abs_pow,pow_succ]
  exact mul_le_mul_of_nonneg_left hx'.le (by positivity)

variable {m : ℕ}

def monic (c : ℝ → Fin m → ℝ) (x y : ℝ) :=
  y^m + ∑ i : Fin m, c x i * y^i.val

def Coefficients (c : ℝ → Fin m → ℝ) :=
  ∀ i, AnalyticAt ℝ (fun x => c x i) 0

theorem analytic_monic {c : ℝ → Fin m → ℝ} (hc : Coefficients c) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => monic c z.1 z.2) (0,0) := by
  unfold monic
  refine (analyticAt_snd.pow _).add (Finset.univ.analyticAt_fun_sum (fun i _ => ?_))
  exact ((hc i).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow _)

theorem tail (c : ℝ → Fin (m+1) → ℝ) (x y : ℝ) :
    monic c x y = c x 0 + y * monic (fun t i => c t i.succ) x y := by
  unfold monic
  rw [Fin.sum_univ_succ,pow_succ,mul_add,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  simp_rw [show ∀ i : Fin m, c x i.succ * (y^i.val*y) = y*(c x i.succ*y^i.val)
    from fun i => by ring]
  ring

theorem roots {c : ℝ → Fin m → ℝ} (hc : Coefficients c) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), monic c z.1 z.2 = 0 → z.2 ≠ 0 →
      |z.1|^n ≤ |z.2| := by
  induction m with
  | zero =>
    exact ⟨0,Eventually.of_forall fun z h => by simp [monic] at h⟩
  | succ m ih =>
    let d (t : ℝ) (i : Fin m) := c t i.succ
    have hd : Coefficients d := fun i => hc i.succ
    have hx : Tendsto Prod.fst (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) := continuousAt_fst.tendsto
    by_cases h : ∀ᶠ x in 𝓝 (0:ℝ), c x 0 = 0
    · obtain ⟨n,hn⟩ := ih hd
      refine ⟨n,?_⟩
      filter_upwards [hx.eventually h,hn] with z hz hn' he hne
      rw [tail,hz,zero_add] at he
      exact hn' ((mul_eq_zero.mp he).resolve_left hne) hne
    obtain ⟨n,hn⟩ := scalar (hc 0) h
    have ht : Tendsto (fun z : ℝ × ℝ => |z.1| * |monic d z.1 z.2|) (𝓝 (0,0)) (𝓝 0) := by
      simpa using hx.abs.mul (analytic_monic hd).continuousAt.abs.tendsto
    refine ⟨n+1,?_⟩
    filter_upwards [hx.eventually hn,ht.eventually (gt_mem_nhds one_pos)] with z hz hk he _
    rw [tail] at he
    change c z.1 0 + z.2 * monic d z.1 z.2 = 0 at he
    have h₁ : |z.1|^n ≤ |z.2| * |monic d z.1 z.2| := by
      rw [eq_neg_of_add_eq_zero_left he,abs_neg,abs_mul] at hz
      exact hz
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans (by
      rw [mul_assoc,mul_comm |monic d z.1 z.2|]
      exact mul_le_of_le_one_right (abs_nonneg _) hk.le)

theorem relation {D : ℝ × ℝ → ℝ} (ha : AnalyticAt ℝ D (0,0))
    (hd : ¬ (fun w : ℝ => D (0,w)) =ᶠ[𝓝 0] 0) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), D z = 0 → z.2 ≠ 0 → |z.1|^n ≤ |z.2| := by
  obtain ⟨m,c,u,hc,_,hu,h₀,h⟩ := exists_weierstrass ha hd
  have hc' : Coefficients c := fun i =>
    ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).analyticAt _).comp hc
  obtain ⟨n,hn⟩ := roots hc'
  refine ⟨n,?_⟩
  filter_upwards [h,hu.continuousAt.eventually_ne h₀,hn] with z hz hne hn' he
  rw [hz] at he
  exact hn' ((mul_eq_zero.mp he).resolve_right hne)

end Plane.Growth
