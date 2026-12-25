import Plane.JointExclusion

/-! # Every nonzero periodic orbit in the joint construction lies on a root circle -/

namespace Plane.Joint
open Evolution Set Filter Topology

variable {F : ℂ → ℂ} {k : ℝ → ℝ} {f b g : Evolution ℂ} {x : ℂ}

/-- A strict sign at every crossing of the initial circle precludes a return. -/
private theorem no_return_of_crossing (hf : f.Solves F) (hc : f.ForwardComplete)
    {c : ℝ} (hc' : c ≠ 0) (hs : ∀ w : ℂ, ‖w‖ = ‖x‖ → c * inner ℝ w (F w) < 0) :
    ¬ f.Returns x := by
  rintro ⟨T,hT,_,he⟩
  let p (t : ℝ) := c * ‖f.run x t‖^2
  let d (t : ℝ) := c * (2 * inner ℝ (f.run x t) (F (f.run x t)))
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt p (d t) t :=
    (hf x t ht (hc x t ht)).norm_sq.const_mul c
  have hn (t : ℝ) (ht : p t = p T) : d t < 0 := by
    unfold p at ht
    rw [he] at ht
    have hq := mul_left_cancel₀ hc' ht
    have hr : ‖f.run x t‖ = ‖x‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp hq
    unfold d
    linarith [hs _ hr]
  have hle := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T+T)
    (f := p) (f' := d) (B := fun _ => p T) (B' := fun _ => 0)
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1).hasDerivWithinAt) (by simp [p,he,f.start])
    (fun t => hasDerivAt_const t _) (fun t _ => hn t)
  have hm : IsLocalMax p T := by
    filter_upwards [Icc_mem_nhds hT (lt_add_of_pos_right T hT)] with t ht
    exact hle ht
  exact (hn T rfl).ne (hm.hasDerivAt_eq_zero (hd T hT.le))

/-- An extremum at the time seam can be taken at time T, in the
interior of the doubled interval. -/
private theorem critical_peak {T : ℝ} (hT : 0 < T) {p d : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt p (d t) t)
    (he : ∀ t, 0 ≤ t → p (T+t) = p t) :
    ∃ t ∈ Icc 0 T, d t = 0 ∧ ∀ s ∈ Icc 0 T, p s ≤ p t := by
  have hc : ContinuousOn p (Icc 0 T) := fun t ht =>
    (hd _ ht.1).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hc
  obtain ⟨t,ht,ht',hval⟩ : ∃ t, 0 < t ∧ t ≤ T ∧ p t = p u := by
    rcases hu.1.eq_or_lt with h | h
    · refine ⟨T,hT,le_rfl,?_⟩
      rw [← h]
      simpa using he 0 le_rfl
    · exact ⟨u,h,hu.2,rfl⟩
  have hle (s : ℝ) (hs : s ∈ Icc 0 T) : p s ≤ p t := hval.symm ▸ hmax hs
  refine ⟨t,⟨ht.le,ht'⟩,?_,hle⟩
  have hm : IsLocalMax p t := by
    filter_upwards [Icc_mem_nhds ht (show t < T+T by linarith)] with s hs
    by_cases hs' : s ≤ T
    · exact hle s ⟨hs.1,hs'⟩
    have hst := he (s-T) (by linarith)
    rw [add_sub_cancel] at hst
    exact hst.le.trans (hle _ ⟨by linarith,by linarith [hs.2]⟩)
  exact hm.hasDerivAt_eq_zero (hd t ht.le)

section
variable
    (hi : ∀ z, 1 ≤ Y z → dy F z = 0 → k (‖z‖^2) ≠ 1 →
      ∀ w : ℂ, ‖w‖ = ‖z‖ → (k (‖z‖^2) - 1) * inner ℝ w (F w) < 0)
    (lo : ∀ z, Y z ≤ 1 → z ≠ 0 → k (‖z‖^2) ≠ 1 → inner ℝ z (F z) ≠ 0)
    (circle : ∀ z, k (‖z‖^2) = 1 → ∀ t, 0 ≤ t → ‖f.run z t‖ = ‖z‖)
    (hf : f.Solves F) (hinv : Inverted f b g)

include hi lo circle hf hinv

theorem returns_root (hp : f.Returns x) (hx : x ≠ 0) : k (‖x‖^2) = 1 := by
  obtain ⟨T,hT,_,he⟩ := hp
  have hc := hinv.original
  have hd (t : ℝ) (ht : 0 ≤ t) := hf x t ht (hc x t ht)
  have hper (t : ℝ) (ht : 0 ≤ t) : f.run x (T+t) = f.run x t := by
    rw [f.evolve _ _ _ hT.le ht (hc _ _ (add_nonneg hT.le ht)),he]
  by_contra hn
  have hne (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : k (‖f.run x t‖^2) ≠ 1 := by
    intro hr
    have hr' := circle _ hr (T-t) (sub_nonneg.mpr ht.2)
    rw [← f.evolve _ _ _ ht.1 (sub_nonneg.mpr ht.2) (hc _ _ (by linarith)),
      add_sub_cancel,he] at hr'
    exact hn (by rwa [hr'])
  have hy (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => Y (f.run x s)) (dy F (f.run x t)) t := by
    convert! (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)).pow 2 using 1
    norm_num [dy]
  obtain ⟨u,hu,hu',hmax⟩ := critical_peak hT hy (fun t ht => by rw [hper _ ht])
  rcases le_total 1 (Y (f.run x u)) with hhi|hlo
  · have hp' : f.Returns (f.run x u) := by
      refine ⟨T,hT,hc _ _ hT.le,?_⟩
      rw [← f.evolve _ _ _ hu.1 hT.le (hc _ _ (by linarith [hu.1])),add_comm,hper _ hu.1]
    exact no_return_of_crossing hf hc (sub_ne_zero.mpr (hne _ hu))
      (hi _ hhi hu' (hne _ hu)) hp'
  · obtain ⟨v,hv,hv',_⟩ := critical_peak hT (fun t ht => (hd t ht).norm_sq)
      (fun t ht => by rw [hper _ ht])
    exact lo _ ((hmax v hv).trans hlo) (hinv.reverse.nonzero hx hv.1 (hc _ _ hv.1))
      (hne v hv) (by linarith)

theorem inverted_returns_root (hp : g.Returns x) (hx : x ≠ 0) :
    k (‖invPoint x‖^2) = 1 := by
  apply returns_root hi lo circle hf hinv _ (mt invPoint_zero_iff.mp hx)
  apply (hinv.reverse.returns_iff _).mpr
  obtain ⟨T,hT,_,he⟩ := hp
  refine ⟨T,hT,hinv.backward _ _ hT.le,?_⟩
  have hh := congrArg invPoint (hinv.formula (invPoint x) T hT.le)
  rw [invPoint_twice,he,invPoint_twice] at hh
  exact hh.symm

end

open Real

/-- A root gives a genuine positive-time return by rigid rotation. -/
theorem rescaled_returns_of_root {G : ℂ → ℂ} (hf : ODE.Realizes f (rescaled k G))
    (hz : k (‖x‖ ^ 2) = 1) (hc : f.ForwardComplete) : f.Returns x := by
  let ω := exp (-4*‖x‖^2) * exp (- (‖x‖^2)^2) * exp (-8*‖x‖^2)
  have hw : 0 < ω := by unfold ω; positivity
  let γ (u : ℝ) := Complex.exp (((ω*u:ℝ):ℂ)*Complex.I)*x
  have hn (u : ℝ) : ‖γ u‖ = ‖x‖ := by simp only [γ,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have hs : ODE.Solves (rescaled k G) x γ := by
    refine ⟨by simp [γ],fun u _ => ?_⟩
    have hd := (((((hasDerivAt_id' u).const_mul ω).ofReal_comp).mul_const Complex.I).cexp).mul_const x
    convert! hd.hasDerivWithinAt using 1
    simp only [rescaled,combined,hn,hz,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,
      Complex.real_smul,Complex.ofReal_zero,zero_add]
    simp only [γ,ω,Complex.ofReal_mul,Complex.ofReal_one]
    ring
  have ht := div_pos Real.two_pi_pos hw
  refine ⟨_,ht,hc _ _ ht.le,?_⟩
  rw [(hf.maximal _ _ hs _ ht.le).2]
  unfold γ
  rw [mul_div_cancel₀ _ hw.ne']
  simp [Complex.exp_two_pi_mul_I]

theorem inverted_returns_of_root {G : ℂ → ℂ} (hf : ODE.Realizes f (rescaled k G))
    (hinv : Inverted f b g) (hz : k (‖invPoint x‖ ^ 2) = 1) : g.Returns x := by
  obtain ⟨T,hT,_,he⟩ := (hinv.reverse.returns_iff _).mp
    (rescaled_returns_of_root hf hz hinv.original)
  refine ⟨T,hT,hinv.inverted _ _ hT.le,?_⟩
  simpa only [invPoint_twice,he] using hinv.formula (invPoint x) T hT.le

open Escape
variable {U : ℕ → ℕ → Prop} {K : ℕ → ℝ → ℝ} {H : Formula} {e j : ℕ}
    (hh : BandScore U H) (hf : f.Solves (rescaled (K j) (aux H e)))
    (ho : ODE.Realizes f (rescaled (K j) (aux H e))) (hinv : Inverted f b g)

include hh hf ho hinv

theorem rescaled_returns_iff (hx : x ≠ 0) :
    f.Returns x ↔ K j (‖x‖^2) = 1 :=
  ⟨fun hp => returns_root (fun _ => high_zero hh) (fun _ => low_zero hh)
    (rescaled_ring ho) hf hinv hp hx,
    fun hz => rescaled_returns_of_root ho hz hinv.original⟩

theorem inverted_returns_iff (hx : x ≠ 0) :
    g.Returns x ↔ K j (‖invPoint x‖^2) = 1 :=
  ⟨fun hp => inverted_returns_root (fun _ => high_zero hh) (fun _ => low_zero hh)
    (rescaled_ring ho) hf hinv hp hx,
    inverted_returns_of_root ho hinv⟩

end Plane.Joint
