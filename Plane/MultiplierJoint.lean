import Plane.MultiplierBranch
import Plane.JointResult

/-! # Return derivatives of the joint family after inversion -/
noncomputable section
namespace Plane.Joint
open Real Evolution Filter Topology Plane.Cycle Escape

private theorem continuous_factor {K : ℝ → ℝ} {G : ℂ → ℂ}
    (hk : Continuous K) (hg : Continuous G) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (factorAt K G) z := by
  have hi : ContinuousAt invPoint z := by
    simp only [show (invPoint : ℂ → ℂ) = fun w => (‖w‖^2)⁻¹ • w from funext invPoint_def]
    exact ((continuousAt_id.norm.pow 2).inv₀ (by simp [hz])).smul continuousAt_id
  unfold factorAt
  dsimp only
  fun_prop

theorem inverted_factor {K : ℝ → ℝ} {G : ℂ → ℂ} (hk : Differentiable ℝ K)
    (hg : Continuous G) {w : ℂ} (hw : w ≠ 0) (hr : K (‖invPoint w‖^2) = 1) :
    Multiplier.Factor (invField (rescaled K G)) w (transverseRate K (‖invPoint w‖^2)) := by
  let R := ‖w‖^2
  let s := R⁻¹
  have hs : ‖invPoint w‖^2 = s := by rw [invPoint_norm,inv_pow]
  have hR : R ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
  have hk' : K s = 1 := hs ▸ hr
  let B (u : ℝ) := K u⁻¹ - 1
  have hB : HasDerivAt B (deriv K s * (-(R^2)⁻¹)) R :=
    ((hk s).hasDerivAt.comp R (hasDerivAt_inv hR)).sub_const 1
  have h₀ : B R = 0 := sub_eq_zero.mpr hk'
  refine ⟨fun z => dslope B R (‖z‖^2) * factorAt K G z,fun y hy => ⟨?_,?_⟩⟩
  · have he : ‖invPoint y‖^2 = s := by rw [invPoint_norm,hy,inv_pow]
    have hf : factorAt K G y = 2*R^2 * exp (-s^2) * (-(exp (-4*s)*s)) := by
      simp only [factorAt,he,hk',hy,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_sub]
      rfl
    dsimp only
    rw [hy,hf,hs]
    change dslope B R R * _ = _
    rw [dslope_same,hB.deriv]
    unfold transverseRate
    field_simp
  have hny : y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ norm_ne_zero_iff.mpr hw)
  filter_upwards [eventually_ne_nhds hny] with z hz
  have hc : ContinuousAt (dslope B R) (‖z‖^2) := by
    by_cases hu : ‖z‖^2 = R
    · rw [hu]; exact continuousAt_dslope_same.mpr hB.differentiableAt
    exact (continuousAt_dslope_of_ne hu).mpr
      ((hk.continuous.continuousAt.comp (continuousAt_inv₀ (by simp [hz]))).sub continuousAt_const)
  have hrz : ContinuousAt (fun w : ℂ => ‖w‖^2) z := continuousAt_id.norm.pow 2
  refine ⟨(hc.comp (f := fun w : ℂ => ‖w‖^2) hrz).mul (continuous_factor hk.continuous hg hz),?_⟩
  rw [rate_formula,Pi.mul_apply]
  have hh := sub_smul_dslope B R (‖z‖^2)
  rw [h₀,sub_zero,smul_eq_mul] at hh
  change B (‖z‖^2) * _ = _
  rw [← hh]
  unfold R
  ring


variable {U V : ℕ → ℕ → Prop} {K : ℕ → ℝ → ℝ} {H : Formula} {i : ℕ} {w : ℂ}
  {f : Evolution ℂ}

theorem periodic_root (hh : BandScore U H) (hk : Cross.Data V K)
    (hd : f.Solves (jointField H K i)) (hw : w ≠ 0) (hp : f.Returns w) :
    K i.unpair.2 (‖invPoint w‖^2) = 1 ∧ (∀ t ≥ 0, f.live w t) ∧
      ODE.Solves (jointField H K i) w (f.run w) := by
  obtain ⟨T,ht,hl,he⟩ := hp
  have hu := live_all ht hl he
  have ho : ODE.Solves (jointField H K i) w (f.run w) :=
    ⟨f.start _,fun t ht => (hd w t ht (hu t ht)).hasDerivWithinAt⟩
  obtain ⟨g,hg,_,hr⟩ := orbit_model hh hk i.unpair.1 i.unpair.2
  have h := hg.maximal w _ ho T ht.le
  exact ⟨(hr w hw).mp ⟨T,ht,h.1,h.2.trans he⟩,hu,ho⟩

/-- A positive return of the inverted field comes from a height root.
The derivative is taken on a section in the original Cartesian coordinates. -/
theorem return_derivative (hh : BandScore U H) (hk : Cross.Classified V K)
    (hd : f.Solves (jointField H K i)) (hw : w ≠ 0) (hp : f.Returns w) :
    let s := ‖invPoint w‖^2
    let d := transverseRate (K i.unpair.2) s
    exp (d * period s) ≠ 1 ∧ ∃ r : ReturnData f (jointField H K i) w,
      r.T = period s ∧ HasDerivAt r.branch.P (exp (d * period s)) 0 := by
  intro s d
  obtain ⟨hz,hu,ho⟩ := periodic_root hh hk.toData hd hw hp
  have hn := transverse_ne (i := i) hk hw hz
  have hf : ContDiff ℝ 1 (jointField H K i) := (smooth hh hk.toData i).1.of_le (by simp)
  have hv : ODE.Solves (jointField H K i) w (orbit w) :=
    ⟨orbit_start _,(orbit_solution (aux H i.unpair.1) hw hz).isIntegralCurveOn _⟩
  have heq := ho.unique hv hf.locallyLipschitz
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖f.run w t‖ = ‖w‖ := by
    rw [heq ht,orbit_norm]
  have hT : f.run w (period s) = w := (heq (period_pos s).le).trans (orbit_return _)
  have hfac := inverted_factor ((hk.smooth i.unpair.2).differentiable (by simp))
    (aux_growth hh i.unpair.1).1.continuous hw hz
  exact ⟨by rw [ne_eq,exp_eq_one_iff]; exact mul_ne_zero hn (period_pos _).ne',
    hfac.branch hf.continuous hd hw hnorm (on_root _ hw hz)
      (neg_ne_zero.mpr (frequency_pos _).ne') (period_pos _) (hu _ (period_pos _).le) hT⟩

theorem joint_hyperbolic (hh : BandScore U H) (hk : Cross.Classified V K)
    (hd : f.Solves (jointField H K i)) (hw : w ≠ 0) (hp : f.Returns w) :
    Hyperbolic f (jointField H K i) w := by
  obtain ⟨hn,s,_,he⟩ := return_derivative hh hk hd hw hp
  exact ⟨s,_,hn,he⟩

end Plane.Joint
