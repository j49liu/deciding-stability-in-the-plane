import Plane.GrowthPreparation

/-! # Analytic division by variation of the prepared function -/

namespace Plane.Divide
open Filter Topology

private theorem variation {P U : ℝ → ℝ} {a b p u : ℝ}
    (hp : HasDerivAt P p 0) (hu : HasDerivAt U u 0) (hn : U 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, a + t * b = P t * U t) :
    b = a * (u / U 0) + U 0 * p := by
  have ha : a = P 0 * U 0 := by simpa using he.self_of_nhds
  have hb : HasDerivAt (fun t => a + t * b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a
  rw [hb.unique ((hp.fun_mul hu).congr_of_eventuallyEq he),ha,mul_assoc,
    mul_div_cancel₀ _ hn,add_comm,mul_comm p]

private theorem directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {z : E} (hh : AnalyticAt ℝ h z) (v : E) :
    AnalyticAt ℝ (fun w => fderiv ℝ h w v) z :=
  ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hh.fderiv

/-- Prepare `g + ε f` in the last variable. At ε = 0 the polynomial
derivative has degree below the order of g, since the leading
coefficient is fixed. The logarithmic derivative of the unit gives q. -/
theorem analytic {f g : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0,0))
    (hg : AnalyticAt ℝ g (0,0)) (hn : ¬ (fun y : ℝ => g (0,y)) =ᶠ[𝓝 0] 0) :
    ∃ (m : ℕ) (c : ℝ → Fin m → ℝ) (q u : ℝ × ℝ → ℝ),
      (∀ i, AnalyticAt ℝ (fun x => c x i) 0) ∧ AnalyticAt ℝ q (0,0) ∧
      AnalyticAt ℝ u (0,0) ∧ u (0,0) ≠ 0 ∧
      (∀ᶠ y in 𝓝 (0:ℝ), g (0,y) = y^m * u (0,y)) ∧
      (∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), f z = g z * q z +
        u z * ∑ i : Fin m, c z.1 i * z.2^i.val) := by
  let G : (ℝ × ℝ) × ℝ → ℝ := fun w => g (w.1.1,w.2) + w.1.2 * f (w.1.1,w.2)
  have hG : AnalyticAt ℝ G ((0,0),0) := by
    have hx : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.2)) ((0,0),0) :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have he : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ => w.1.2) ((0,0),0) :=
      analyticAt_snd.comp analyticAt_fst
    exact (hg.comp_of_eq hx rfl).add (he.mul (hf.comp_of_eq hx rfl))
  have hord : ¬ (fun y : ℝ => G ((0,0),y)) =ᶠ[𝓝 0] 0 := by simpa [G] using hn
  obtain ⟨m,A,U,hA,hA0,hU,hU0,he⟩ := Growth.exists_weierstrass hG hord
  let B := fun (i : Fin m) (w : ℝ × ℝ) => A w i
  have hB (i : Fin m) : AnalyticAt ℝ (B i) (0,0) :=
    ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).analyticAt _).comp hA
  let c := fun (x : ℝ) (i : Fin m) => fderiv ℝ (B i) (x,0) (0,1)
  let J := fun (z : ℝ × ℝ) => ((z.1,(0:ℝ)),z.2)
  let u := U ∘ J
  let D := fun z => fderiv ℝ U (J z) ((0,1),0)
  have hJ : AnalyticAt ℝ J (0,0) :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  have hu : AnalyticAt ℝ u (0,0) := hU.comp_of_eq hJ rfl
  have hD : AnalyticAt ℝ D (0,0) :=
    (directional hU ((0,1),0)).comp_of_eq hJ rfl
  refine ⟨m,c,D / u,u,?_,hD.div hu hU0,hu,hU0,?_,?_⟩
  · intro i
    have hj : AnalyticAt ℝ (fun x : ℝ => (x,(0:ℝ))) 0 :=
      analyticAt_id.prod analyticAt_const
    exact (directional (hB i) (0,1)).comp_of_eq hj rfl
  · have ht : Tendsto (fun y : ℝ => (((0:ℝ),(0:ℝ)),y)) (𝓝 0) (𝓝 ((0,0),0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually he] with y hy
    simpa [G,hA0,u,J] using hy
  have hB' : ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), ∀ i, AnalyticAt ℝ (B i) (z.1,0) := by
    have ht : Tendsto (fun z : ℝ × ℝ => (z.1,(0:ℝ))) (𝓝 (0,0)) (𝓝 (0,0)) :=
      continuousAt_fst.prodMk_nhds tendsto_const_nhds
    exact eventually_all.mpr fun i => ht.eventually (hB i).eventually_analyticAt
  filter_upwards [hB',hJ.continuousAt.eventually hU.eventually_analyticAt,
    hJ.continuousAt.eventually he.eventually_nhds,hu.continuousAt.eventually_ne hU0]
    with z hb hv hv' hne
  let P := fun t : ℝ => z.2 ^ m + ∑ i : Fin m, A (z.1,t) i * z.2 ^ i.val
  let W := fun t : ℝ => ((z.1,t),z.2)
  have hi : HasDerivAt (fun t : ℝ => (z.1,t)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hw : HasDerivAt W ((0,1),0) 0 := hi.prodMk (hasDerivAt_const _ _)
  have hc (i : Fin m) : HasDerivAt (fun t => A (z.1,t) i) (c z.1 i) 0 :=
    (hb i).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hi
  have hp : HasDerivAt P (∑ i : Fin m, c z.1 i * z.2 ^ i.val) 0 :=
    (HasDerivAt.fun_sum fun i _ => (hc i).mul_const (z.2 ^ i.val)).const_add _
  have hd : HasDerivAt (U ∘ W) (D z) 0 :=
    hv.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := W) 0 hw
  exact variation hp hd hne (hw.continuousAt.eventually hv')

end Plane.Divide
