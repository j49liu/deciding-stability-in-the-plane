import Plane.ResolveCenterFactor

/-!
# Analytic primitives and first-order division at a corner

We solve a triangular analytic differential equation to construct
a primitive. All division identities below hold as germs.
-/
noncomputable section
namespace Plane.Weak
open Filter Topology Set

abbrev P := ℝ × ℝ

theorem primitive {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) :
    ∃ b : ℝ → ℝ, AnalyticAt ℝ b 0 ∧ b 0 = 0 ∧
      ∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt b (a y) y := by
  let F : ℝ × P → P := fun p => (1,a p.2.1)
  have hF : AnalyticAt ℝ F 0 :=
    analyticAt_const.prod (ha.comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl)
  obtain ⟨g,U,hU,δ,hδ,hg⟩ := Dulac.GermFlow.analytic_local hF
  have h₀ : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ,hδ⟩
  obtain ⟨hz,ht⟩ := hg 0 (mem_of_mem_nhds hU)
  let c : ℝ → P := fun t => g (0,t)
  have hc : AnalyticAt ℝ c 0 := (ht 0 h₀).1.comp (analyticAt_const.prod analyticAt_id)
  have hd (t) (h : t ∈ Ioo (-δ) δ) : HasDerivAt c (1,a (c t).1) t := (ht t h).2
  have hx (t) (h : t ∈ Ioo (-δ) δ) : HasDerivAt (fun u => (c u).1) 1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t h)
  have he : EqOn (fun u => (c u).1) id (Ioo (-δ) δ) := by
    apply (convex_Ioo (-δ) δ).eqOn_of_fderivWithin_eq
      (fun t h => (hx t h).differentiableAt.differentiableWithinAt)
      differentiableOn_id isOpen_Ioo.uniqueDiffOn _ h₀ (congrArg Prod.fst hz)
    intro t ht'
    exact ((hx t ht').hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (isOpen_Ioo.uniqueDiffOn t ht')).trans
      ((hasDerivAt_id t).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_Ioo.uniqueDiffOn t ht')).symm
  refine ⟨fun u => (c u).2,analyticAt_snd.comp hc,congrArg Prod.snd hz,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds h₀] with t ht'
  have h₁ : HasDerivAt (fun u => (c u).2) (a (c t).1) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht')
  rw [show (c t).1 = t from he ht'] at h₁
  exact h₁

theorem divide {f : P → ℝ} (hf : AnalyticAt ℝ f 0) (hz : ∀ x, f (x,0) = 0) :
    ∃ Q : P → ℝ, AnalyticAt ℝ Q 0 ∧ ∀ᶠ z in 𝓝 (0:P), f z = z.2 * Q z := by
  have h : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i < 1, iteratedDeriv i (fun t => f (x,t)) 0 = 0 := by
    filter_upwards with x i hi
    obtain rfl : i = 0 := by omega
    simp [hz]
  obtain ⟨Q,hQ,he,_⟩ := Resolve.Center.divide hf h
  exact ⟨Q,hQ,by simpa only [pow_one] using! he⟩

theorem split_y {f : P → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ R : P → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ z in 𝓝 (0:P), f z = f (z.1,0) + z.2 * R z := by
  have h : AnalyticAt ℝ (fun z : P => f z - f (z.1,0)) 0 :=
    hf.sub (hf.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl)
  obtain ⟨R,hR,he⟩ := divide h (fun _ => sub_self _)
  exact ⟨R,hR,he.mono fun z hz => sub_eq_iff_eq_add'.mp hz⟩

theorem split_x {f : P → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ R : P → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ z in 𝓝 (0:P), f z = f (0,z.2) + z.1 * R z := by
  have hs : AnalyticAt ℝ (fun z : P => (z.2,z.1)) 0 := analyticAt_snd.prod analyticAt_fst
  obtain ⟨Q,hQ,he⟩ := split_y (hf.comp_of_eq hs rfl)
  exact ⟨_,hQ.comp_of_eq hs rfl,hs.continuousAt.tendsto.eventually he⟩

theorem factor {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) (hz : a 0 = 0) :
    ∃ B : ℝ → ℝ, AnalyticAt ℝ B 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), a t = t * B t := by
  have h : AnalyticAt ℝ (fun z : P => a z.2) 0 := ha.comp_of_eq analyticAt_snd rfl
  obtain ⟨Q,hQ,he⟩ := divide h (fun _ => hz)
  have hs : AnalyticAt ℝ (fun t : ℝ => ((0:ℝ),t)) 0 := analyticAt_const.prod analyticAt_id
  exact ⟨_,hQ.comp_of_eq hs rfl,hs.continuousAt.tendsto.eventually he⟩

theorem difference {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) :
    ∃ D : P → ℝ, AnalyticAt ℝ D 0 ∧
      ∀ᶠ z in 𝓝 (0:P), a (z.1+z.2) = a z.1 + z.2 * D z := by
  have h : AnalyticAt ℝ (fun z : P => a (z.1+z.2)) 0 :=
    ha.comp_of_eq (analyticAt_fst.add analyticAt_snd) (by simp)
  obtain ⟨D,hD,he⟩ := split_y h
  exact ⟨D,hD,by simpa using he⟩

end Plane.Weak
