import Plane.GrowthMatrix

/-! # Minimize on a side of the square

The minimum of the absolute value occurs at an endpoint or at an
interior critical point. In the second case the characteristic
equation bounds the value from below.
-/

noncomputable section
namespace Plane.Growth
open Set Filter Topology

variable {m : ℕ} {c : ℝ → Fin m → ℝ} {x y : ℝ}

private theorem derivative (c : ℝ → Fin m → ℝ) (x y : ℝ) :
    ∃ d : ℝ, HasDerivAt (monic c x) d y ∧
      d*y = m*y^m + ∑ i : Fin m, (c x i*i.val)*y^i.val := by
  let D (i : ℕ) := (i:ℝ)*y^(i-1)
  have hd (i : ℕ) : HasDerivAt (fun z : ℝ => z^i) (D i) y := by
    simpa only [D,mul_one] using (hasDerivAt_id' y).fun_pow i
  have hD (i : ℕ) : D i*y = i*y^i := by
    cases i with
    | zero => simp [D]
    | succ i => simp only [D,Nat.succ_sub_one,mul_assoc,pow_succ]
  refine ⟨D m + ∑ i : Fin m, c x i * D i.val,?_,?_⟩
  · exact (hd m).fun_add (HasDerivAt.fun_sum fun i _ => (hd i.val).const_mul (c x i))
  · rw [add_mul,hD,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc,hD,mul_assoc]

theorem min_equation (hm : 0 < m)
    (h : IsLocalMin (fun z => (monic c x z)^2) y) (hne : monic c x y ≠ 0) :
    equation c (x,monic c x y) = 0 := by
  obtain ⟨d,hd,he⟩ := derivative c x y
  have hx := h.hasDerivAt_eq_zero (hd.fun_pow 2)
  have hd₀ : d = 0 := (mul_eq_zero.mp hx).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hne))
  apply equation_zero hm
  rw [← he,hd₀,zero_mul]

private theorem endpoints (hc : Coefficients c) (g : ℝ → ℝ)
    (hg : AnalyticAt ℝ g 0) (h₀ : g 0 = 0) :
    ∃ n : ℕ, ∀ᶠ x in 𝓝 (0:ℝ), monic c x (g x) ≠ 0 → |x|^n ≤ |monic c x (g x)| := by
  have ha : AnalyticAt ℝ (fun x => monic c x (g x)) 0 :=
    (analytic_monic hc).comp_of_eq (analyticAt_id.prod hg) (by simp [h₀])
  by_cases h : ∀ᶠ x in 𝓝 (0:ℝ), monic c x (g x) = 0
  · exact ⟨0,h.mono fun _ he hn => (hn he).elim⟩
  obtain ⟨n,hn⟩ := scalar ha h
  exact ⟨n,hn.mono fun _ hv _ => hv⟩

theorem square_minimum (hc : Coefficients c) (hm : 0 < m)
    (hz : monic c 0 0 = 0) :
    ∃ n : ℕ, ∀ᶠ x in 𝓝 (0:ℝ), (∀ y, |y| ≤ |x| → monic c x y ≠ 0) →
      ∀ y, |y| ≤ |x| → |x|^n ≤ |monic c x y| := by
  obtain ⟨n₁,h₁⟩ := endpoints hc id analyticAt_id rfl
  obtain ⟨n₂,h₂⟩ := endpoints hc (fun x => -x) analyticAt_id.neg (neg_zero)
  obtain ⟨k,hk⟩ := relation (equation_analytic hc) (equation_regular c)
  have ht : Tendsto (fun z : ℝ × ℝ => (z.1,monic c z.1 z.2)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    have h := (analytic_monic hc).continuousAt.tendsto
    rw [hz] at h
    exact continuousAt_fst.tendsto.prodMk_nhds h
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hk)
  refine ⟨n₁+n₂+k,?_⟩
  have hr' : ∀ᶠ x : ℝ in 𝓝 0, |x| < min r 1 := by
    simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.eventually
      (gt_mem_nhds (show |(0:ℝ)| < min r 1 by simpa using lt_min hr one_pos))
  filter_upwards [h₁,h₂,hr'] with x hx hx' hu hne y hy
  have hs : Continuous (fun u => (monic c x u)^2) :=
    (continuous_iff_continuousAt.mpr fun u =>
      (derivative c x u).choose_spec.1.continuousAt).pow 2
  have hy' : y ∈ Icc (-|x|) |x| := abs_le.mp hy
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y,hy'⟩ hs.continuousOn
  refine le_trans ?_ (sq_le_sq.mp (hmin hy'))
  have hv' := abs_le.mpr hv
  have hn := hne v hv'
  have hle (i : ℕ) (hi : i ≤ n₁+n₂+k) :=
    pow_le_pow_of_le_one (abs_nonneg x) (lt_min_iff.mp hu).2.le hi
  rcases hv'.eq_or_lt with h|h
  · rcases abs_eq_abs.mp h with rfl|rfl
    · exact (hle n₁ (by omega)).trans (hx hn)
    · exact (hle n₂ (by omega)).trans (hx' hn)
  · have ht' := hmin.isLocalMin (Icc_mem_nhds (abs_lt.mp h).1 (abs_lt.mp h).2)
    have hdist : dist (x,v) ((0,0) : ℝ × ℝ) < r := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_eq_left hv']
      exact (lt_min_iff.mp hu).1
    exact (hle k (by omega)).trans (he hdist (min_equation hm ht' hn) hn)

end Plane.Growth
