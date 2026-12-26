import Plane.ArmTransverse
import Plane.ResolveCenterFactor

/-! # Analytic division in a transverse coordinate -/

noncomputable section
namespace Plane.Sector
open Filter Topology
open scoped ComplexConjugate

variable {X : ℂ → ℂ} {γ : ℝ → ℂ} {v : ℂ} {s : ℝ} {k : ℕ}

/-- The parameter of the arm is determined by projection perpendicular
to the fixed transverse direction. -/
theorem transverse_coordinates (ha : AnalyticAt ℝ γ s)
    (hv : normalCLM (deriv γ s) v ≠ 0) :
    ∃ q u : ℂ → ℝ, AnalyticAt ℝ q (γ s) ∧ AnalyticAt ℝ u (γ s) ∧
      (∀ᶠ y in 𝓝 (γ s), y = γ (q y) + u y • v) ∧
      ∀ a : ℝ, q (γ s + a • v) = s ∧ u (γ s + a • v) = a := by
  let N := normalCLM v
  let A := alongCLM v
  let g := N ∘ γ
  have hn : v ≠ 0 := fun h => hv (h ▸ map_zero _)
  have hN : N v = 0 := by rw [show N = normalCLM v from rfl,normal_det,mul_comm,sub_self]
  have hA : A v ≠ 0 := by
    change (conj v * v).re ≠ 0
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact (Complex.normSq_pos.mpr hn).ne'
  have hg : AnalyticAt ℝ g s := (N.analyticAt _).comp ha
  have hd : deriv g s ≠ 0 := by
    rw [(N.hasFDerivAt.comp_hasDerivAt _ ha.differentiableAt.hasDerivAt).deriv]
    unfold N
    rw [normal_det] at hv ⊢
    intro he
    apply hv
    linear_combination -he
  let b := hg.hasStrictDerivAt.localInverse _ _ _ hd
  let q := b ∘ N
  have hq : AnalyticAt ℝ q (γ s) :=
    (hg.analyticAt_localInverse hd).comp_of_eq (N.analyticAt _) rfl
  have hq0 : q (γ s) = s := (hg.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  let u := fun y => A (y - γ (q y)) / A v
  have hu : AnalyticAt ℝ u (γ s) :=
    ((A.analyticAt _).comp (analyticAt_id.sub (ha.comp_of_eq hq hq0))).div_const
  refine ⟨q,u,hq,hu,?_,?_⟩
  · have hb : ∀ᶠ t in 𝓝 (N (γ s)), g (b t) = t :=
      hg.hasStrictDerivAt.eventually_right_inverse hd
    filter_upwards [N.continuous.continuousAt.eventually hb] with y hy
    change N (γ (q y)) = N y at hy
    apply mul_left_cancel₀ (show conj v ≠ 0 by simpa)
    apply Complex.ext
    · change A y = A (γ (q y) + u y • v)
      rw [map_add,map_smul,smul_eq_mul,show u y = A (y - γ (q y)) / A v from rfl,
        div_mul_cancel₀ _ hA,map_sub,add_sub_cancel]
    · change N y = N (γ (q y) + u y • v)
      rw [map_add, hy, map_smul, hN, smul_zero, add_zero]
  intro a
  have he : q (γ s + a • v) = s := by
    change b (N (γ s + a • v)) = s
    rw [map_add,map_smul,hN,smul_zero,add_zero]
    exact hq0
  refine ⟨he,?_⟩
  unfold u
  rw [he,add_sub_cancel_left,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ hA]

private theorem projected_factor (ha : AnalyticAt ℝ γ s) (hx : AnalyticAt ℝ X (γ s))
    (hl : ∀ᶠ t in 𝓝 s, ∀ j < k, diff X v j (γ t) = 0) (L : ℂ →L[ℝ] ℝ) :
    ∃ g : ℝ × ℝ → ℝ, AnalyticAt ℝ g (0,0) ∧
      (∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), L (X (γ (s+p.1) + p.2 • v)) = p.2^k * g p) ∧
      L (diff X v k (γ s)) = (k.factorial:ℝ) * g (0,0) := by
  let f := fun p : ℝ × ℝ => L (X (γ (s+p.1) + p.2 • v))
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => γ (s+p.1)) (0,0) :=
    ha.comp_of_eq (analyticAt_const.add analyticAt_fst) (by simp)
  have hf : AnalyticAt ℝ f (0,0) := (L.analyticAt _).comp
    (hx.comp_of_eq (hs.add (analyticAt_snd.smul analyticAt_const)) (by simp))
  have ht : Tendsto (fun a : ℝ => s+a) (𝓝 0) (𝓝 s) := by
    simpa using (tendsto_const_nhds (α := ℝ) (x := s)).add (tendsto_id (x := 𝓝 (0:ℝ)))
  have h : ∀ᶠ a in 𝓝 (0:ℝ), ∀ i < k, iteratedDeriv i (fun t => f (a,t)) 0 = 0 := by
    filter_upwards [ht.eventually hl,ht.eventually
      (ha.continuousAt.eventually hx.eventually_analyticAt)] with a hu ha'
    intro i hi
    exact (projected_diff ha' v i L).trans (by rw [hu i hi,map_zero])
  obtain ⟨g,hg,he,hg0⟩ := Resolve.Center.divide hf h
  refine ⟨g,hg,he,(projected_diff hx v k L).symm.trans ?_⟩
  simpa only [f,add_zero] using hg0.self_of_nhds

theorem transverse_factor (ha : AnalyticAt ℝ γ s) (hx : AnalyticAt ℝ X (γ s))
    (hv : normalCLM (deriv γ s) v ≠ 0)
    (hl : ∀ᶠ t in 𝓝 s, ∀ j < k, diff X v j (γ t) = 0) :
    ∃ (u : ℂ → ℝ) (U : ℂ → ℂ), AnalyticAt ℝ u (γ s) ∧ AnalyticAt ℝ U (γ s) ∧
      (∀ᶠ y in 𝓝 (γ s), X y = u y ^ k • U y) ∧
      diff X v k (γ s) = (k.factorial : ℝ) • U (γ s) ∧
      (∀ᶠ a in 𝓝 (0:ℝ), u (γ s + a • v) = a) := by
  obtain ⟨q,u,hq,hu,hy,hray⟩ := transverse_coordinates ha hv
  obtain ⟨g,hg,hg',hg0⟩ := projected_factor ha hx hl Complex.reCLM
  obtain ⟨h,hh,hh',hh0⟩ := projected_factor ha hx hl Complex.imCLM
  let p := fun y => (q y - s, u y)
  have hp : AnalyticAt ℝ p (γ s) := (hq.sub analyticAt_const).prod hu
  have hp0 : p (γ s) = (0,0) := by
    have h0 := hray 0
    simp only [zero_smul,add_zero] at h0
    simp [p,h0]
  let U := fun y => Complex.equivRealProdCLM.symm (g (p y), h (p y))
  have hU : AnalyticAt ℝ U (γ s) :=
    (Complex.equivRealProdCLM.symm.analyticAt _).comp
      ((hg.comp_of_eq hp hp0).prod (hh.comp_of_eq hp hp0))
  refine ⟨u,U,hu,hU,?_,?_,.of_forall fun a => (hray a).2⟩
  · have ht : Tendsto p (𝓝 (γ s)) (𝓝 (0,0)) := hp0 ▸ hp.continuousAt.tendsto
    filter_upwards [hy,ht.eventually hg',ht.eventually hh'] with y he h1 h2
    have he' : γ (s + (p y).1) + (p y).2 • v = y := by
      simp only [p,add_sub_cancel]
      exact he.symm
    rw [he'] at h1 h2
    apply Complex.ext
    · rw [Complex.smul_re,smul_eq_mul]
      exact h1
    · rw [Complex.smul_im,smul_eq_mul]
      exact h2
  unfold U
  rw [hp0]
  apply Complex.ext
  · rw [Complex.smul_re,smul_eq_mul]
    exact hg0
  · rw [Complex.smul_im,smul_eq_mul]
    exact hh0

end Plane.Sector
