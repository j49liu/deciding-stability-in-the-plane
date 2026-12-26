import Plane.SectorRadial

/-!
# Separation of analytic half-branches

For an arc of order m, taking the mth root of the radius gives a
regular analytic parameter. Two direction functions become analytic
on a common power scale, so the identity theorem decides the local
geometric alternatives.
-/
noncomputable section
namespace Plane.Sector
open Filter Topology Set Slit

/-- After a positive integral power substitution, the direction on
positive radii agrees with a two-sided analytic germ. -/
def Ramified (v : ℝ → ℂ) : Prop :=
  ∃ (m : ℕ) (g : ℝ → ℂ), 0 < m ∧ AnalyticAt ℝ g 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), v (t^m) = g t

variable {γ δ v w : ℝ → ℂ} {a b : ℝ}

private theorem root_unit {g : ℝ → ℂ} (hg : AnalyticAt ℝ g 0) (hn : g 0 ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ (∀ t, 0 < u t) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), u t ^ m = ‖g t‖ := by
  have hs : AnalyticAt ℝ (fun t => ‖g t‖^2) 0 := by
    have hr := (Complex.reCLM.analyticAt _).comp hg
    have hi := (Complex.imCLM.analyticAt _).comp hg
    simp only [Complex.sq_norm,Complex.normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hl : AnalyticAt ℝ (fun t => Real.log ‖g t‖) 0 := by
    have h := (hs.log (pow_pos (norm_pos_iff.mpr hn) _)).div
      (analyticAt_const (v := (2:ℝ))) (by norm_num)
    convert! h using 1
    ext t
    simp only [Pi.div_apply,Real.log_pow,Nat.cast_ofNat]
    ring
  refine ⟨fun t => Real.exp (Real.log ‖g t‖ / m),
    (hl.div analyticAt_const hm').rexp',fun _ => Real.exp_pos _,?_⟩
  filter_upwards [hg.continuousAt.eventually_ne hn] with t ht
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hm',Real.exp_log (norm_pos_iff.mpr ht)]

private theorem invert_parameter {u : ℝ → ℝ} (ha : AnalyticAt ℝ u 0) (hu : ∀ t, 0 < u t) :
    ∃ p : ℝ → ℝ, AnalyticAt ℝ p 0 ∧ p 0 = 0 ∧ Tendsto p (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), p t * u (p t) = t := by
  let f (t : ℝ) := t * u t
  have hf : AnalyticAt ℝ f 0 := analyticAt_id.mul ha
  have hz : f 0 = 0 := zero_mul _
  have hd : deriv f 0 ≠ 0 := by
    have hh : HasDerivAt f (1*u 0 + 0*deriv u 0) 0 :=
      (hasDerivAt_id' (0:ℝ)).mul ha.differentiableAt.hasDerivAt
    rw [hh.deriv,one_mul,zero_mul,add_zero]
    exact (hu 0).ne'
  let p := hf.hasStrictDerivAt.localInverse _ _ _ hd
  have hp : AnalyticAt ℝ p 0 := hz ▸ hf.analyticAt_localInverse hd
  have hp₀ : p 0 = 0 := by
    have h : p (f 0) = 0 := (hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
    rwa [hz] at h
  have he : ∀ᶠ t in 𝓝 (0:ℝ), p t * u (p t) = t := by
    have h : ∀ᶠ t in 𝓝 (f 0), f (p t) = t := hf.hasStrictDerivAt.eventually_right_inverse hd
    rwa [hz] at h
  refine ⟨p,hp,hp₀,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩,he⟩
  · simpa [hp₀] using hp.continuousAt.continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact (mul_pos_iff_of_pos_right (hu _)).mp (ht'.trans_gt ht)

theorem Radial.ramified (h : Radial γ v a) (ha : AnalyticAt ℝ γ 0) : Ramified v := by
  have hn : ¬ ∀ᶠ t in 𝓝 (0:ℝ), γ t = 0 := by
    intro hz
    obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 a from
      Ioo_mem_nhdsGT h.pos).and (hz.filter_mono nhdsWithin_le_nhds)).exists
    have hh := h.mono (left_mem_Icc.mpr h.pos.le) ⟨ht.1.le,ht.2.le⟩ ht.1
    simp [he,h.origin] at hh
  obtain ⟨m,g,hg,hg₀,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hm : 0 < m := by
    by_contra! hm'
    have hh := he.self_of_nhds
    simp [h.origin,Nat.eq_zero_of_le_zero hm'] at hh
    exact hg₀ hh.symm
  obtain ⟨u,hu,hpos,hunit⟩ := root_unit hg hg₀ hm
  obtain ⟨p,hp,hp₀,hp',hinv⟩ := invert_parameter hu hpos
  let f := fun t => (u t ^ m)⁻¹ • g t
  have hf : AnalyticAt ℝ f 0 := ((hu.pow m).inv (pow_ne_zero _ (hpos _).ne')).smul hg
  refine ⟨m,f ∘ p,hm,hf.comp_of_eq hp hp₀,?_⟩
  have hγ : ∀ᶠ s in 𝓝[>] (0:ℝ), v ((s * u s)^m) = f s := by
    filter_upwards [self_mem_nhdsWithin,h.eventually_point,
      he.filter_mono nhdsWithin_le_nhds,hunit.filter_mono nhdsWithin_le_nhds] with s hs hpt he' hu'
    have hs' : 0 < s := hs
    have hnorm : ‖γ s‖ = (s * u s)^m := by
      rw [he',sub_zero,norm_smul,Real.norm_of_nonneg (pow_pos hs' m).le,mul_pow,hu']
    have hne : ‖γ s‖ ≠ 0 := hnorm.trans_ne (pow_ne_zero _ (mul_pos hs' (hpos _)).ne')
    have hv : NormedSpace.normalize (γ s) = v ‖γ s‖ := by
      rw [NormedSpace.normalize,inv_smul_eq_iff₀ hne,Complex.real_smul]
      exact hpt
    rw [← hnorm,← hv,he',sub_zero,NormedSpace.normalize_smul_of_pos (pow_pos hs' m)]
    simp only [f,hu',NormedSpace.normalize]
  filter_upwards [hp'.eventually hγ,hinv.filter_mono nhdsWithin_le_nhds] with t ht hi
  rwa [hi] at ht


private theorem tends_pow {m : ℕ} (hm : 0 < m) :
    Tendsto (fun t : ℝ => t^m) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hh : Continuous (fun t : ℝ => t^m) := by fun_prop
    simpa only [zero_pow hm.ne'] using hh.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht using pow_pos (mem_Ioi.mp ht) m

private theorem eventually_of_pow {P : ℝ → Prop} {m : ℕ} (hm : 0 < m)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), P (t^m)) : ∀ᶠ r in 𝓝[>] (0:ℝ), P r := by
  obtain ⟨b,hb,hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  have hb' : 0 < b := hb
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hb' m)] with r hr
  have hr' : r ∈ Icc ((0:ℝ)^m) (b^m) := by rw [zero_pow hm.ne']; exact ⟨hr.1.le,hr.2.le⟩
  have hc : Continuous (fun t : ℝ => t^m) := by fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb'.le hc.continuousOn hr'
  have ht₀ : 0 < t := ht.1.lt_of_ne fun heq => hr.1.ne' (by simpa [← heq,hm.ne'] using he.symm)
  rw [← he]
  exact hI ⟨ht₀,ht.2⟩

theorem Ramified.separate (hv : Ramified v) (hw : Ramified w) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), v r = w r) ∨ (∀ᶠ r in 𝓝[>] (0:ℝ), v r ≠ w r) := by
  obtain ⟨m,f,hm,hf,he⟩ := hv
  obtain ⟨n,g,hn,hg,hj⟩ := hw
  have hf' : AnalyticAt ℝ (fun t => f (t^n)) 0 :=
    hf.comp_of_eq (analyticAt_id.pow n) (zero_pow hn.ne')
  have hg' : AnalyticAt ℝ (fun t => g (t^m)) 0 :=
    hg.comp_of_eq (analyticAt_id.pow m) (zero_pow hm.ne')
  have hfg : ∀ᶠ t in 𝓝[>] (0:ℝ), v (t^(m*n)) = f (t^n) ∧ w (t^(m*n)) = g (t^m) := by
    filter_upwards [(tends_pow hn).eventually he,(tends_pow hm).eventually hj] with t ht ht'
    exact ⟨by rw [Nat.mul_comm,pow_mul,ht],by rw [pow_mul,ht']⟩
  rcases hf'.eventually_eq_or_eventually_ne hg' with h|h
  · left
    apply eventually_of_pow (Nat.mul_pos hm hn)
    filter_upwards [hfg,h.filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact ht.1.trans (ht'.trans ht.2.symm)
  right
  apply eventually_of_pow (Nat.mul_pos hm hn)
  filter_upwards [hfg,h.filter_mono (nhdsGT_le_nhdsNE 0)] with t ht ht'
  exact fun hh => ht' (ht.1.symm.trans (hh.trans ht.2))

theorem Radial.separate (h : Radial γ v a) (h' : Radial δ w b)
    (ha : AnalyticAt ℝ γ 0) (hb : AnalyticAt ℝ δ 0) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), v r = w r) ∨ (∀ᶠ r in 𝓝[>] (0:ℝ), v r ≠ w r) :=
  (h.ramified ha).separate (h'.ramified hb)

/-- Keep one representative of each direction germ. On a single
positive interval the resulting list is free of duplicates and gives
exactly the original set of directions on every circle. -/
theorem reduce (L : List (ℝ → ℂ)) (h : ∀ v ∈ L, Ramified v) :
    ∃ M : List (ℝ → ℂ), M.Sublist L ∧
      (∀ v ∈ L, ∃ w ∈ M, v =ᶠ[𝓝[>] (0:ℝ)] w) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), (M.map (· r)).Nodup ∧
        ∀ z : ℂ, z ∈ L.map (· r) ↔ z ∈ M.map (· r) := by
  induction L with
  | nil => exact ⟨[],List.Sublist.refl _,by simp,by simp⟩
  | cons v L ih =>
    have hv := h v List.mem_cons_self
    have hL : ∀ w ∈ L, Ramified w := fun w hw => h w (List.mem_cons_of_mem _ hw)
    obtain ⟨M,hM,hg,he⟩ := ih hL
    by_cases hh : ∃ w ∈ M, v =ᶠ[𝓝[>] (0:ℝ)] w
    · obtain ⟨w,hw,hvw⟩ := hh
      refine ⟨M,hM.cons _,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact ⟨w,hw,hvw⟩
        exact hg u hu
      filter_upwards [he,hvw] with r hr hvr
      refine ⟨hr.1,fun z => ?_⟩
      rw [List.map_cons,List.mem_cons,hr.2]
      exact or_iff_right_of_imp fun hz => List.mem_map.mpr ⟨w,hw,hvr.symm.trans hz.symm⟩
    have hd : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w ∈ M, v r ≠ w r := by
      apply (eventually_all_finite M.finite_toSet).mpr
      intro w hw
      exact (hv.separate (hL _ (hM.subset hw))).resolve_left (fun hh' => hh ⟨w,hw,hh'⟩)
    refine ⟨v::M,hM.cons_cons _,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨_,List.mem_cons_self,EventuallyEq.rfl⟩
      obtain ⟨w,hw,he'⟩ := hg _ hu
      exact ⟨w,List.mem_cons_of_mem _ hw,he'⟩
    filter_upwards [he,hd] with r hr hvr
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,hr.2]
    refine ⟨⟨?_,hr.1⟩,fun _ => trivial⟩
    intro hv'
    obtain ⟨w,hw,hwe⟩ := List.mem_map.mp hv'
    exact hvr w hw hwe.symm

end Plane.Sector
