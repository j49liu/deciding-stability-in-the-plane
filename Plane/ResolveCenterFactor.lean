import Plane.ResolveCenter
import Plane.GrowthLift

/-!
# Analytic division along a graph

Use the bounded sequences of the preparation proof to divide a germ by
a power of the last coordinate. The coefficient at order m is determined
by the mth derivative after the lower coefficients have vanished.
-/

noncomputable section
namespace Plane.Resolve.Center
open Filter Topology
open Growth.Weierstrass

private theorem leading {m : ℕ} {g f : ℝ → ℝ} (ha : AnalyticAt ℝ g 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), f t = t^m * g t) :
    iteratedDeriv m f 0 = (m.factorial:ℝ) * g 0 := by
  have he : f =ᶠ[𝓝 0] (fun t => t^m) * g := h
  rw [he.iteratedDeriv_eq m,iteratedDeriv_mul (by fun_prop) ha.contDiffAt]
  rw [Finset.sum_eq_single m]
  · rw [iteratedDeriv_fun_pow_zero]
    simp
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]
  · simp

variable {r : ℝ} {m : ℕ}

private def remainder (r : ℝ) (m : ℕ) (b : B) (t : ℝ) := ev (t/r) (drop m b) / r^m

private theorem remainder_analytic (r : ℝ) (m : ℕ) (b : B) :
    AnalyticAt ℝ (remainder r m b) 0 := by
  have ht : AnalyticAt ℝ (fun t : ℝ => t/r) 0 := analyticAt_id.div_const
  exact ((analyticAt_ev (drop m b)).comp_of_eq (ht.prod analyticAt_const)
    (by simp)).div_const

private theorem remainder_eq {b : B} (hz : ∀ i < m, b i = 0)
    {t : ℝ} (ht : ∀ n c, ev (t/r) (Growth.Weierstrass.shift n c) = (t/r)^n * ev (t/r) c) :
    ev (t/r) b = t^m * remainder r m b t := by
  have he := ht m (drop m b)
  rw [shift_drop m b hz,div_pow,div_mul_eq_mul_div,mul_div_assoc] at he
  exact he

private theorem vanish {b : B} {f : ℝ → ℝ}
    (hr : 0 < r) (h : ∀ᶠ t in 𝓝 (0:ℝ), f t = ev (t/r) b)
    (hz : ∀ i < m, iteratedDeriv i f 0 = 0) : ∀ i < m, b i = 0 := by
  have ht : Tendsto (fun t : ℝ => t/r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).div_const r
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have he : ∀ᶠ t in 𝓝 (0:ℝ), f t = t^i * remainder r i b t := by
      filter_upwards [h,ht.eventually eventually_ev] with t ht' hu
      exact ht'.trans (remainder_eq (fun j hj => ih j hj (hj.trans hi)) hu.1)
    have hv := leading (remainder_analytic _ _ _) he
    rw [hz i hi] at hv
    simpa [remainder,hr.ne',Nat.factorial_ne_zero] using hv.symm

theorem divide {f : ℝ × ℝ → ℝ} (ha : AnalyticAt ℝ f (0,0))
    (h : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i < m, iteratedDeriv i (fun t => f (x,t)) 0 = 0) :
    ∃ g : ℝ × ℝ → ℝ, AnalyticAt ℝ g (0,0) ∧
      (∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), f p = p.2^m * g p) ∧
      (∀ᶠ x in 𝓝 (0:ℝ), iteratedDeriv m (fun t => f (x,t)) 0 = (m.factorial:ℝ) * g (x,0)) := by
  obtain ⟨r,b,hr,hb,he⟩ := exists_lift ha
  let g (p : ℝ × ℝ) := remainder r m (b p.1) p.2
  have hg : AnalyticAt ℝ g (0,0) := by
    have ht : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2/r) (0,0) := analyticAt_snd.div_const
    have hv : AnalyticAt ℝ (fun p : ℝ × ℝ => drop m (b p.1)) (0,0) :=
      ((drop m).analyticAt _).comp (hb.comp_of_eq analyticAt_fst rfl)
    exact ((analyticAt_ev (drop m (b 0))).comp_of_eq (ht.prod hv) (by simp)).div_const
  have hx : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i < m, b x i = 0 := by
    have hu : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [h,hu.eventually he.eventually_nhds] with x hx hx'
    exact vanish hr ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hx') hx
  have ht : Tendsto (fun p : ℝ × ℝ => p.2/r) (𝓝 (0,0)) (𝓝 0) := by
    simpa using (continuousAt_snd.tendsto (x := ((0,0) : ℝ × ℝ))).div_const r
  have hfg : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), f p = p.2^m * g p := by
    filter_upwards [he,ht.eventually eventually_ev,continuousAt_fst.tendsto.eventually hx]
      with p hp hp' hp''
    exact hp.trans (remainder_eq hp'' hp'.1)
  refine ⟨g,hg,hfg,?_⟩
  have hu : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hu.eventually hfg.eventually_nhds] with x hx'
  exact leading (remainder_analytic r m (b x))
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hx')

end Plane.Resolve.Center
