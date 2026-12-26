import Plane.FocalEstimate
import Plane.RotationSection

/-! # Mean values along actual one-turn trajectories -/
noncomputable section
namespace Plane.Focal
open Return Return.Rotation Filter Set Real Topology
open Plane.Cutoff (spin_norm spin_return)

variable {f : ℂ → ℂ} {h : Return.Rotation.Field f} {t : ℝ → ℝ}

def path (h : Return.Rotation.Field f) (r : ℝ) := (flow h).run (r:ℂ)

private theorem small_arcs (h : Return.Rotation.Field f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      (∀ u ∈ Icc 0 (4*π), (flow h).live r u ∧ ‖path h r u‖ < ε ∧ path h r u ≠ 0) ∧
        Nonempty (LogArc f (path h r) r) := by
  obtain ⟨d,hd,hs⟩ := h.arcs ε hε
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  have hn : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hr.1]
  exact hs r (by rw [hn];exact hr.1) (by rw [hn];exact hr.2)

theorem path_small (h : Return.Rotation.Field f)
    (ht : ∀ᶠ r : ℝ in 𝓝[>] 0, t r ∈ Icc 0 (4*π)) :
    Tendsto (fun r => path h r (t r)) (𝓝[>] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [small_arcs h ε hε,ht] with r hr ht
    simpa using (hr.1 _ ht).2.1
  · filter_upwards [small_arcs h 1 one_pos,ht] with r hr ht
    exact (hr.1 _ ht).2.2

private theorem log_mean (h : Return.Rotation.Field f)
    (ht : ∀ᶠ r : ℝ in 𝓝[>] 0, t r ∈ Icc 0 (4*π)) :
    ∃ u : ℝ → ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, u r ∈ Icc 0 (4*π) ∧
      ‖path h r (t r)‖ / r = exp ((f (path h r (u r)) / path h r (u r)).re * t r) := by
  have hw : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∃ u ∈ Icc 0 (4*π),
      ‖path h r (t r)‖ / r = exp ((f (path h r u) / path h r u).re * t r) := by
    filter_upwards [small_arcs h 1 one_pos,ht,self_mem_nhdsWithin] with r hr htr hp
    have h0 : 0 < r := hp
    have hn : ‖(r:ℂ)‖ = r := by simp [abs_of_pos h0]
    obtain ⟨v⟩ := hr.2
    have he (u : ℝ) (hu : u ∈ Icc 0 (4*π)) : ‖path h r u‖ / r = exp (v.l u) := by
      rw [v.shape _ hu,norm_mul,spin_norm (exp_pos _).le,hn,mul_div_cancel_right₀ _ h0.ne']
    have hl : v.l 0 = 0 := by
      apply exp_injective
      rw [exp_zero]
      rw [← he 0 ⟨le_rfl,by positivity⟩,path,(flow h).start,hn,div_self h0.ne']
    rcases htr.1.eq_or_lt with hzero|hpos
    · refine ⟨0,⟨le_rfl,by positivity⟩,?_⟩
      rw [he _ htr,← hzero,hl,mul_zero]
    have hsub : Icc 0 (t r) ⊆ Icc 0 (4*π) := Icc_subset_Icc le_rfl htr.2
    obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope v.l
      (fun u => (f (path h r u) / path h r u).re) hpos
      (fun u hu => (v.radial u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu => v.radial u (hsub (Ioo_subset_Icc_self hu)))
    refine ⟨s,hsub (Ioo_subset_Icc_self hs),?_⟩
    rw [he _ htr,hs',hl,sub_zero,sub_zero,div_mul_cancel₀ _ hpos.ne']
  obtain ⟨S,hS,hS'⟩ := eventually_iff_exists_mem.mp hw
  choose! u hu using hS'
  exact ⟨u,mem_of_superset hS hu⟩

theorem path_ratio (h : Return.Rotation.Field f)
    (ht : ∀ᶠ r : ℝ in 𝓝[>] 0, t r ∈ Icc 0 (4*π)) :
    Tendsto (fun r => ‖path h r (t r)‖ / r) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨u,hu⟩ := log_mean h ht
  have hx := h.ratio_limit.comp (path_small h (t := u) (hu.mono fun _ h => h.1))
  have hr : Tendsto (fun r => (f (path h r (u r)) / path h r (u r)).re) (𝓝[>] 0) (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp hx
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ t) := by
    refine ⟨4*π,?_⟩
    change ∀ᶠ r : ℝ in 𝓝[>] 0, ‖t r‖ ≤ 4*π
    filter_upwards [ht] with r hr
    simpa [abs_of_nonneg hr.1] using hr.2
  have he := (hr.zero_mul_isBoundedUnder_le hb).rexp
  rw [exp_zero] at he
  exact he.congr' (hu.mono fun r hh => hh.2.symm)

theorem return_ratio (m : MapData h) :
    Tendsto (fun r => m.P r / r) (𝓝[>] 0) (𝓝 1) := by
  have hm := near_iff.mp m.near
  refine (path_ratio h (t := m.time)
    (hm.mono fun _ hh => ⟨hh.time_pos.le,hh.bounds.2⟩)).congr' ?_
  filter_upwards [hm] with r hr
  simp [path,hr.value,abs_of_pos hr.radius]

/-- The derivative of an observable at one point, in angular time,
equals its mean increment per radian over the turn. -/
theorem angular_mean (m : MapData h) {G : ℂ → ℝ} (hG : Differentiable ℝ G) :
    ∃ t : ℝ → ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, t r ∈ Icc 0 (4*π) ∧
      G (m.P r) - G r = 2*π * (fderiv ℝ G (path h r (t r)) (f (path h r (t r))) /
        (f (path h r (t r)) / path h r (t r)).im) := by
  have hw : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∃ t ∈ Icc 0 (4*π),
      G (m.P r) - G r = 2*π * (fderiv ℝ G (path h r t) (f (path h r t)) /
        (f (path h r t) / path h r t).im) := by
    filter_upwards [small_arcs h 1 one_pos,near_iff.mp m.near,self_mem_nhdsWithin] with r hr hm hp
    have h0 : 0 < r := hp
    obtain ⟨v⟩ := hr.2
    have hv : Hit h r (v.R (2*π)) (v.θ.symm (2*π)) := by
      have ht := right_mem_Icc.mpr two_pi_pos.le
      refine ⟨v.pos_R h0 _,v.bounds,(hr.1 _ (v.within ht)).1,?_,
        fun _ ht _ hu => v.reject h0 ht hu⟩
      change path h r _ = _
      rw [v.direction ht,spin_return]
    let X (s : ℝ) := path h r (v.θ.symm s)
    let D (s : ℝ) := fderiv ℝ G (X s) (f (X s)) / (f (X s) / X s).im
    have hd (s : ℝ) (hs : s ∈ Icc 0 (2*π)) : HasDerivAt (G ∘ X) (D s) s := by
      have hu := v.within hs
      have hθ := HasDerivAt.of_local_left_inverse v.θ.symm.continuous.continuousAt
        (v.angular _ hu) (v.pos _ hu).ne' (Eventually.of_forall v.θ.apply_symm_apply)
      have hX : HasDerivAt (path h r) (f (X s)) (v.θ.symm s) :=
        LocalFlow.solves_lip h.lip (hr.1 _ hu).1
      convert! (hG (X s)).hasFDerivAt.comp_hasDerivAt s (hX.scomp s hθ) using 1
      simp only [D,X,map_smul,smul_eq_mul,div_eq_inv_mul]
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ D two_pi_pos
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => hd s (Ioo_subset_Icc_self hs))
    have hx : X (2*π) = (m.P r:ℂ) := by rw [hm.unique hv]; exact hv.value
    have hx' : X 0 = (r:ℂ) := by dsimp only [X]; rw [v.clock_zero,path,(flow h).start]
    simp only [Function.comp_apply,hx,hx',sub_zero] at he
    exact ⟨_,v.within (Ioo_subset_Icc_self hs),by
      change _ = 2*π * D s
      rw [he,mul_div_cancel₀ _ two_pi_pos.ne']⟩
  obtain ⟨S,hS,hS'⟩ := eventually_iff_exists_mem.mp hw
  choose! u hu using hS'
  exact ⟨u,mem_of_superset hS hu⟩

end Plane.Focal
