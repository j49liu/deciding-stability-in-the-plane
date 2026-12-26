import Plane.MultiplierRate

/-! # The derivative of an actual Poincaré return

The local section uses a linear coordinate centered at the periodic
point. Squared-radius displacement differs from this coordinate by a
factor nonzero at the base point. The two factors cancel in the limit.
-/
noncomputable section
namespace Plane.Multiplier
open Real Filter Set Topology Evolution Plane.Cycle

variable {F : ℂ → ℂ} {x : ℂ} {f : Evolution ℂ} {d ω T : ℝ}

private def sec (x v : ℂ) (r : ℝ) := 2 * inner ℝ x v + r * ‖v‖^2

private theorem secant (x v : ℂ) (r : ℝ) :
    ‖(move (x,v) r).1‖^2 - ‖x‖^2 = r * sec x v r := by
  change ‖x + r • v‖^2 - ‖x‖^2 = _
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sec]
  ring

private theorem slope_limit {P μ : ℝ → ℝ} {a : ℝ} {v : ℂ}
    (hv : inner ℝ x v ≠ 0) (hp : P 0 = 0) (hc : Tendsto P (𝓝 0) (𝓝 0))
    (hm : Tendsto μ (𝓝 0) (𝓝 a))
    (he : ∀ᶠ r in 𝓝 (0:ℝ), ‖(move (x,v) (P r)).1‖^2 - ‖x‖^2 =
      μ r * (‖(move (x,v) r).1‖^2 - ‖x‖^2)) : HasDerivAt P a 0 := by
  have hn : sec x v 0 ≠ 0 := by rw [sec,zero_mul,add_zero]; exact mul_ne_zero two_ne_zero hv
  have hs : Continuous (sec x v) := by unfold sec; fun_prop
  have hq := (hs.tendsto _).comp hc
  have ht := hm.mul (((hs.tendsto 0)).div hq hn)
  rw [div_self hn,mul_one] at ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (ht.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (hq.eventually (eventually_ne_nhds hn)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr hv' hr'
  have hn' : sec x v (P r) ≠ 0 := hv'
  have hr₀ : r ≠ 0 := hr'
  rw [secant,secant] at hr
  simp only [Pi.div_apply,Function.comp_apply,slope_def_field,hp,sub_zero]
  field_simp
  linarith

private theorem branch_limit (s : ReturnData f F x) :
    Tendsto s.branch.P (𝓝 0) (𝓝 0) := by
  have ht : Tendsto s.branch.time (𝓝 0) (𝓝 s.T) := by
    simpa only [s.branch.zero] using s.branch.continuous.tendsto
  have hl : ((x,s.v),s.T) ∈ domain f := s.live
  have hd := (cont_D.continuousAt (open_domain.mem_nhds hl)).tendsto.comp
    ((line_limit (x,s.v)).prodMk_nhds ht)
  have he : D f (x,s.v) s.T = 0 := by simp [D,effect,s.fixed]
  simpa only [he,zero_div,add_zero] using!
    (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).add (hd.div_const (‖s.v‖^2))

private theorem speed_eq (hw : F x = ω • (Complex.I*x)) (v : ℂ) :
    speed F v x = ω * inner ℝ x v := by
  rw [speed,hw]
  change _ = ω * (v * star x).re
  simp [Complex.real_smul]
  ring

/-- Every transverse branch through the circle, at any positive return
time, has the same exponential formula for its linear part. -/
theorem Factor.derivative (h : Factor F x d) (hd : f.Solves F)
    (ho : ∀ t ≥ 0, ‖f.run x t‖ = ‖x‖) (hw : F x = ω • (Complex.I*x))
    (s : ReturnData f F x) :
    HasDerivAt s.branch.P (exp (d*s.T)) 0 := by
  have hv : inner ℝ x s.v ≠ 0 := by
    have hs := s.transverse
    rw [speed_eq hw] at hs
    exact right_ne_zero_of_mul hs.ne'
  have hn : s.v ≠ 0 := fun he => hv (by rw [he,inner_zero_right])
  have ht : Tendsto s.branch.time (𝓝 0) (𝓝 s.T) := by
    simpa only [s.branch.zero] using s.branch.continuous.tendsto
  obtain ⟨μ,hm,he⟩ := h.displacement hd (live_all s.pos s.live s.fixed) ho
    (y := fun r => (move (x,s.v) r).1) (line_limit (x,s.v)).fst_nhds s.pos ht
  refine slope_limit hv (s.branch.fixed s.fixed) (branch_limit s) hm ?_
  filter_upwards [he,s.branch.hit hn] with r hr hh
  rwa [hh] at hr

theorem Factor.branch (h : Factor F x d) (hc : Continuous F) (hd : f.Solves F)
    (hx : x ≠ 0) (ho : ∀ t ≥ 0, ‖f.run x t‖ = ‖x‖) (hw : F x = ω • (Complex.I*x))
    (hn : ω ≠ 0) (ht : 0 < T) (hl : f.live x T) (he : f.run x T = x) :
    ∃ s : ReturnData f F x, s.T = T ∧ HasDerivAt s.branch.P (exp (d*T)) 0 := by
  have hs : 0 < speed F (ω • x) x := by
    rw [speed_eq hw,real_inner_smul_right,real_inner_self_eq_norm_sq,← mul_assoc,← sq]
    exact mul_pos (sq_pos_of_ne_zero hn) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  obtain ⟨a,b,hm,hb⟩ := window_exists (U := univ) hc hd hx ht hl he hs (fun _ _ => trivial)
  obtain ⟨s⟩ := hb.branch hc isOpen_univ hd hm he
  let r : ReturnData f F x := ⟨ω • x,T,ht,hl,he,hs,s⟩
  exact ⟨r,rfl,h.derivative hd ho hw r⟩

theorem Factor.hyperbolic (h : Factor F x d) (hc : Continuous F) (hd : f.Solves F)
    (hx : x ≠ 0) (ho : ∀ t ≥ 0, ‖f.run x t‖ = ‖x‖) (hw : F x = ω • (Complex.I*x))
    (hn : ω ≠ 0) (hp : f.Returns x) (hd' : d ≠ 0) : Hyperbolic f F x := by
  obtain ⟨T,ht,hl,he⟩ := hp
  obtain ⟨s,_,hs⟩ := h.branch hc hd hx ho hw hn ht hl he
  exact ⟨s,_,by rw [ne_eq,exp_eq_one_iff]; exact mul_ne_zero hd' ht.ne',hs⟩

end Plane.Multiplier
