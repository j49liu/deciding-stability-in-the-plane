import Plane.FoliateDefs
import Plane.ResolveCompact

/-!
# Isolation and lower bounds for the divided adjugate

The determinant creates one extra factor of the new exceptional coordinate.
The derivative of the chart is bounded near the origin, so an estimate for
its product with the lifted field gives an estimate for the field itself.
-/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Resolve Filter Topology

variable {F G : Pt → Pt} {A : Jet} {s : Bool} {c : ℝ} {m d e : ℕ}

private theorem axis_nonzero (h : Expansion A G) (ha : ∃ j, A (0,j) ≠ 0) :
    ∀ᶠ y in 𝓝 (0:ℝ), y ≠ 0 → G ![0,y] ≠ 0 := by
  obtain ⟨j,hj⟩ := ha
  have hk : ∃ k, A (0,j) k ≠ 0 := by
    by_contra! hk
    exact hj (funext hk)
  obtain ⟨k,hk⟩ := hk
  rcases (h.axis_series k).analyticAt.eventually_eq_zero_or_eventually_ne_zero with he|he
  · have hv : (fun y : ℝ => G ![0,y] k) =ᶠ[𝓝 0] fun _ => 0 := he
    have hd := hv.iteratedDeriv_eq j
    rw [h.axis_deriv,iteratedDeriv_const,ite_self] at hd
    exact (mul_ne_zero (by positivity) hk hd).elim
  filter_upwards [eventually_nhdsWithin_iff.mp he] with y hy hn hz
  exact hy hn (congrFun hz k)

theorem Step.alone (h : Step A F s c m G) (ha : Alone F) : Alone G := by
  have ht : Tendsto (fun z : Pt => z 1) (𝓝 0) (𝓝 0) := (continuous_apply 1).continuousAt
  filter_upwards [h.factor,(chart_tendsto s c).eventually ha,
    ht.eventually (axis_nonzero h.expansion h.leading.divide)] with z hf hz hy hg
  by_cases hx : z 0 = 0
  · have he : (![0,z 1] : Pt) = z := by funext i; fin_cases i <;> first | exact hx.symm | rfl
    have hv : z 1 = 0 := by_contra fun hn => hy hn (he ▸ hg)
    rw [← he,hv]
    funext i
    fin_cases i <;> rfl
  have hu := fderiv_adj s c z (F (chart s c z))
  rw [hf,hg,smul_zero,map_zero] at hu
  exact (chart_ne_zero hx s c (hz ((smul_eq_zero.mp hu.symm).resolve_left
    (mul_ne_zero (sign_ne s) hx)))).elim

private theorem weighted_bound (h : Bound F s d e) :
    Bound (fun z => (sign s * z (first s)) • F z) s (d+1) e := by
  obtain ⟨l,hl,hb⟩ := h
  refine ⟨l,hl,?_⟩
  filter_upwards [hb] with z hz hx hy
  have hs : |sign s| = 1 := by cases s <;> norm_num [sign]
  rw [norm_smul,Real.norm_eq_abs,abs_mul,hs,one_mul,pow_succ]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hz hx hy) (abs_nonneg _))

private theorem remove_derivative
    (h : Bound (fun z => fderiv ℝ (chart s c) z (G z)) false d e) :
    Bound G false d e := by
  have hc : ContDiff ℝ 1 (chart s c) := by
    apply contDiff_pi.mpr
    intro i
    cases s <;> fin_cases i <;> simp [chart] <;> fun_prop
  let M := ‖fderiv ℝ (chart s c) 0‖ + 1
  have hm : 0 < M := by unfold M; positivity
  have hu : ∀ᶠ z in 𝓝 (0:Pt), ‖fderiv ℝ (chart s c) z‖ < M :=
    ((hc.continuous_fderiv one_ne_zero).norm.tendsto 0).eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨l,hl,hb⟩ := h
  refine ⟨l/M,div_pos hl hm,?_⟩
  filter_upwards [hb,hu] with z hz hu hx hy
  have hh := ((hz hx hy).trans ((fderiv ℝ (chart s c) z).le_opNorm _)).trans
    (mul_le_mul_of_nonneg_right hu.le (norm_nonneg (G z)))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hm,mul_comm ‖G z‖]
  exact hh

theorem Step.bound_pair (h : Step A F s c m G) (hb : Bound F s d e) :
    Bound G false (d+1+e-m) (keep c e) := by
  apply remove_derivative (s := s) (c := c)
  apply (weighted_bound hb).step (c := c) (m := m)
  filter_upwards [h.factor] with z hz
  have he := fderiv_adj s c z (F (chart s c z))
  rw [hz,map_smul] at he
  cases s <;> exact he.symm

theorem Step.bound (h : Step A F false c m G) (hb : Bound F false d 0) :
    Bound G false (d+1-m) 0 := by
  simpa [keep] using h.bound_pair hb

theorem Alone.axis (ha : Alone F) (hf : Expansion A F) (s : Bool) :
    ∃ i, A (idx s i) ≠ 0 := by
  by_contra! he
  have hz : ∀ᶠ z in 𝓝 (0:Pt), z (first s) = 0 → z = 0 := by
    filter_upwards [ha,hf] with z h₁ h₂ hx
    apply h₁
    apply h₂.unique
    apply hasSum_zero.congr_fun
    rintro ⟨i,j⟩
    cases s
    · change z 0 = 0 at hx
      by_cases hi : i = 0
      · subst i
        simp [term,show A (0,j) = 0 from he j]
      simp [term,hx,zero_pow hi]
    · change z 1 = 0 at hx
      by_cases hj : j = 0
      · subst j
        simp [term,show A (i,0) = 0 from he i]
      simp [term,hx,zero_pow hj]
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp hz
  obtain ⟨v,hv,ht⟩ := exists_between hr
  cases s
  · have he : dist (![0,v] : Pt) 0 < r := by simp [norm_point,abs_of_pos hv,hr,ht]
    exact hv.ne' (congrFun (hu he rfl) 1)
  · have he : dist (![v,0] : Pt) 0 < r := by simp [norm_point,abs_of_pos hv,hr,ht]
    exact hv.ne' (congrFun (hu he rfl) 0)

theorem Alone.contact (ha : Alone F) (hf : Expansion A F) (s : Bool) :
    ∃ i a, Contact A s i a := by
  classical
  let i := decide (Inv A s)
  have he : i = true ↔ Inv A s := decide_eq_true_iff
  have hn : ∃ j, A (idx s j) (if i then second s else first s) ≠ 0 := by
    by_contra! hn
    by_cases hi : i = true
    · obtain ⟨k,hk⟩ := ha.axis hf s
      have h₁ := he.mp hi k
      have h₂ := hn k
      rw [ite_eq_left hi] at h₂
      apply hk
      funext l
      cases s <;> fin_cases l <;> first | exact h₁ | exact h₂
    apply hi
    apply he.mpr
    simpa [Inv,hi] using hn
  exact ⟨i,Nat.find hn,he,fun j hj => by_contra (fun hh =>
    (Nat.not_le_of_gt hj) (Nat.find_min' hn hh)),Nat.find_spec hn⟩

theorem Step.contact (h : Step A F s c m G) (ha : Alone F) (t : Bool) :
    ∃ i a, Contact (child A s c m) t i a :=
  (h.alone ha).contact h.expansion t

end Plane.Foliate
