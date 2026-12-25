import Plane.DepartureAnalytic

/-!
# Departure at a corner

For positive transverse eigenvalue choose the width from a power
inequality y^n ≤ a x^m. The integers n,m permit a narrow strip when
the normal eigenvalue vanishes and a wide strip when it is positive.
-/

noncomputable section
namespace Plane.Departure
open Complex Filter Topology Set Metric Evolution LocalFlow

def Quadrant (F : ℂ → ℂ) :=
  ∃ γ : ℝ → ℂ, Tendsto γ atBot (𝓝 0) ∧
    ∀ t, t ≤ 0 → HasDerivAt γ (F (γ t)) t ∧ 0 < (γ t).re ∧ 0 < (γ t).im

namespace Corner

variable {p q : ℂ → ℝ} {F : ℂ → ℂ}

def Good (p : ℂ → ℝ) := ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < p (x:ℂ)

theorem nonneg (hp : ContinuousAt p 0) (h : Good p) : 0 ≤ p 0 := by
  have hu : Tendsto (fun x : ℝ => p (x : ℂ)) (𝓝 0) (𝓝 (p 0)) :=
    hp.comp_of_eq continuous_ofReal.continuousAt ofReal_zero
  exact ge_of_tendsto (hu.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (h.mono fun _ ht => ht.le)

theorem width (hp : AnalyticAt ℝ p 0) (hs : Good p) (hβ : 0 < q 0) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Even n ∧ ∃ a : ℝ, 0 < a ∧
      (m:ℝ)*p 0 < n*q 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), 0 < z.re → z.im^n ≤ a*z.re^m → 0 < p z := by
  rcases (nonneg hp.continuousAt hs).eq_or_lt with h0|h0
  · let ψ : ℝ → ℝ := fun _ => 0
    have hψ : AnalyticAt ℝ ψ 0 := analyticAt_const
    have he (x : ℝ) : graph ψ x = (x : ℂ) := Complex.ext rfl rfl
    have hneq : ¬ ∀ᶠ x in 𝓝 0, p (graph ψ x) = 0 := by
      intro h
      obtain ⟨x,hx,hx'⟩ := (hs.and (h.filter_mono nhdsWithin_le_nhds)).exists
      exact hx.ne (by rw [← he x,hx'])
    obtain ⟨m,hm,c,hc,hc0,hce⟩ := finite_order hp h0.symm hψ rfl hneq
    have hc' : 0 < c 0 := by
      by_contra! h
      have hu := (hce.and (hc.eventually (gt_mem_nhds (h.lt_of_ne hc0)))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))
      obtain ⟨x,⟨he',hc''⟩,hpos,hx⟩ := (hu.and (hs.and
        (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin))).exists
      rw [← he x,he'] at hpos
      exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.le _) (le_of_lt hc''))
    obtain ⟨A,hA,_,hA'⟩ := transverse hp hψ rfl
    obtain ⟨η,hη,hη'⟩ := Nullcline.choose_width hc hA hc'
    refine ⟨2,m*2,by decide,by positivity,by decide,η^2,by positivity,
      by rw [← h0,mul_zero]; positivity,?_⟩
    have ht : Tendsto re (𝓝 (0:ℂ)) (𝓝 0) := continuous_re.continuousAt
    filter_upwards [ht.eventually hce,hη'] with z hz hu
    intro hx hy
    let v := z.im/z.re^m
    have hv : |v| ≤ η := by
      rw [pow_mul,← mul_pow] at hy
      rw [show v = z.im/z.re^m from rfl,abs_div,div_le_iff₀ (abs_pos.mpr (pow_ne_zero _ hx.ne'))]
      simpa [abs_mul,abs_of_pos hη] using sq_le_sq.mp hy
    rw [hA',hz,show ψ z.re = 0 from rfl,sub_zero]
    convert! mul_pos (pow_pos hx m) (hu v hv) using 1
    unfold v
    field_simp
  · obtain ⟨k,hk⟩ := exists_nat_gt (p 0 / q 0)
    have hh := (div_lt_iff₀ hβ).mp hk
    refine ⟨2*(k+1),1,by positivity,one_pos,even_two_mul _,1,one_pos,?_,?_⟩
    · push_cast
      nlinarith [(Nat.cast_nonneg (α := ℝ) k)]
    · exact (hp.continuousAt.eventually (lt_mem_nhds h0)).mono fun _ h _ _ => h

private theorem vertical {y r : ℝ → ℝ} {B : ℝ}
    (h0 : 0 < y 0) (hd : ∀ t, 0 ≤ t → HasDerivAt y (-(y t*r t)) t)
    (hB : ∀ t, 0 ≤ t → r t < B) (T : ℝ) (hT : 0 ≤ T) : 0 < y T := by
  let u t := -(Real.exp (B*t)*y t)
  let d t := -(Real.exp (B*t)*y t*(B-r t))
  have hu (t : ℝ) (ht : 0 ≤ t) : HasDerivAt u (d t) t := by
    convert! ((((hasDerivAt_id' t).const_mul B).exp).mul (hd _ ht)).neg using 1
    unfold d
    ring
  have hi : u 0 ≤ -(y 0/2) := by simp [u]; linarith
  have hh := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T)
    (f := u) (f' := d) (B := fun _ => -(y 0/2)) (B' := fun _ => 0)
    (fun t h => (hu _ h.1).continuousAt.continuousWithinAt)
    (fun t h => (hu _ h.1).hasDerivWithinAt) hi (fun _ => hasDerivAt_const ..)
    (fun t h he => by
      have hp : 0 < Real.exp (B*t)*y t := by unfold u at he; linarith
      exact neg_neg_of_pos (mul_pos hp (sub_pos.mpr (hB t h.1))))
    (right_mem_Icc.mpr hT)
  unfold u at hh
  exact pos_of_mul_pos_right (by linarith : 0 < Real.exp (B*T)*y T) (Real.exp_pos _).le


private theorem backward (hf : LocallyLipschitz F) (hz : F 0 = 0) {g : ℂ → ℝ}
    (hg : Continuous g) (hK : IsCompact (portion g 1))
    (ht : ∀ z : ℂ, z.re = 0 → g z ≤ 0 → z = 0)
    (hi : ∀ x : ℝ, 0 < x → g (x:ℂ) < 0) {B : ℝ}
    (hs : ∀ᶠ z in 𝓝 0, Faces F g 1 z ∧ (F z).im = z.im*q z ∧ q z < B) :
    Quadrant F := by
  obtain ⟨δ,hδ,hcomp,h⟩ := shorten hK ht hs
  have start (ε : ℝ) (hε : 0 < ε) :
      ∃ z : ℂ, ‖z‖ < ε ∧ 0 < z.re ∧ z.re < δ ∧ g z < 0 := by
    obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hε hδ)
    exact ⟨(x:ℂ),by rw [norm_real,Real.norm_eq_abs,abs_of_pos hx]
                    exact (lt_min_iff.mp hx').1,hx,(lt_min_iff.mp hx').2,hi _ hx⟩
  let S : Strip ℂ := ⟨reCLM,g,δ,hδ,hg,hcomp,ht,start⟩
  have hp : S.Progress F := fun z hz' hx => ((h _ hz').1 hx hz'.2.2).1
  have hface : S.Inward (-F) := by
    intro z hz' hx hg'
    obtain ⟨L,hL,hl⟩ := ((h _ hz').1 hx hz'.2.2).2 hg'
    exact ⟨L,hL,by simpa only [Pi.neg_apply,map_neg,neg_lt_zero,one_mul] using hl⟩
  have hmem : (↑(δ/2):ℂ) ∈ S.U :=
    ⟨half_pos hδ,half_lt_self hδ,hi _ (half_pos hδ)⟩
  have hcont : ContinuousAt (fun y : ℝ => (↑(δ/2):ℂ) + y*I) 0 := by fun_prop
  have hmem' : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), (↑(δ/2):ℂ) + y*I ∈ S.U :=
    (hcont.eventually (S.openU.mem_nhds (by simpa using hmem :
      (↑(δ/2):ℂ) + (↑(0:ℝ):ℂ)*I ∈ S.U))).filter_mono nhdsWithin_le_nhds
  obtain ⟨y,hy,hy'⟩ := (hmem'.and (show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin)).exists
  let z := (↑(δ/2):ℂ) + y*I
  have him : 0 < z.im := by simpa [z] using hy'
  let b := evolution_lip (F := -F) hf.neg (by simp [hz])
  have hr := reverses_lip hf hz
  have hb : Euler.Traces b (-F) := fun _ _ _ hl => solves_lip hf.neg hl
  have htr := S.backward hr hb hp hface hy
  have hv (T : ℝ) (hT : 0 ≤ T) : 0 < (b.run z T).im := by
    refine vertical (y := im ∘ b.run z) (r := q ∘ b.run z) (B := B)
      (by simpa [b.start]) ?_ (fun t ht' => (h _ (htr t ht').2).2.2) T hT
    intro t ht'
    obtain ⟨hl,hk⟩ := htr t ht'
    have hd := imCLM.hasFDerivAt.comp_hasDerivAt t (hb z t ht' hl)
    have hh : (F (b.run z t)).im = (b.run z t).im*q (b.run z t) := (h _ hk).2.1
    simpa only [Pi.neg_apply,imCLM_apply,neg_im,hh,Function.comp_apply] using! hd
  refine ⟨fun t => b.run z (-t),(S.converges hr hb hf.continuous hp
    (S.nonzero hy) htr).comp tendsto_neg_atBot_atTop,?_⟩
  intro t ht'
  have hn := neg_nonneg.mpr ht'
  obtain ⟨hl,hk⟩ := htr _ hn
  refine ⟨?_,S.positive hk (hr.symm.nonzero (S.nonzero hy) hn hl),hv _ hn⟩
  simpa [Function.comp_def] using (hb z _ hn hl).scomp t (hasDerivAt_neg t)


theorem lifted (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0)
    (hP : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hQ : ∀ᶠ z in 𝓝 0, (F z).im = z.im * q z)
    (hs : Good p) (hβ : 0 < q 0) : Quadrant F := by
  obtain ⟨n,m,hn,hm,he,a,ha,hr,hw⟩ := width hp hs hβ
  let g (z : ℂ) := z.im^n-a*z.re^m
  have hg : Continuous g := by unfold g; fun_prop
  have hK : IsCompact (portion g 1) := by
    apply compact_of_bound hg (M := a+1)
    intro z hu
    have hv : |z.im|^n ≤ a := by
      rw [he.pow_abs]
      exact (sub_nonpos.mp hu.2.2).trans
        (mul_le_of_le_one_right ha.le (pow_le_one₀ hu.1 hu.2.1))
    by_cases h1 : 1 ≤ |z.im|
    · exact ((le_self_pow₀ h1 hn.ne').trans hv).trans (le_add_of_nonneg_right one_pos.le)
    linarith
  have ht (z : ℂ) (hx : z.re = 0) (hu : g z ≤ 0) : z = 0 := by
    have hv : z.im^n = 0 := by
      have hh := sub_nonpos.mp hu
      rw [hx,zero_pow hm.ne',mul_zero] at hh
      exact hh.antisymm (he.pow_nonneg _)
    exact Complex.ext hx (by_contra fun hh => (pow_ne_zero n hh) hv)
  have hi (x : ℝ) (hx : 0 < x) : g (x:ℂ) < 0 := by
    simp only [g,ofReal_im,ofReal_re,zero_pow hn.ne',zero_sub]
    exact neg_neg_of_pos (by positivity)
  refine backward (q := q) (B := q 0 + 1) hf hz hg hK ht hi ?_
  have hlim : ContinuousAt (fun z => (n:ℝ)*q z - (m:ℝ)*p z) 0 :=
    (continuousAt_const.mul hq.continuousAt).sub (continuousAt_const.mul hp.continuousAt)
  filter_upwards [hw,hP,hQ,hq.continuousAt.eventually (gt_mem_nhds (lt_add_one _)),
    hlim.eventually (lt_mem_nhds (sub_pos.mpr hr))] with z hw' hx hy hq' hr'
  refine ⟨?_,hy,hq'⟩
  intro hz' hle
  refine ⟨by rw [hx]; exact mul_pos hz' (hw' hz' (sub_nonpos.mp hle)),fun heq => ?_⟩
  refine ⟨_,(imCLM.hasFDerivAt.pow n).sub ((reCLM.hasFDerivAt.pow m).const_mul a),?_⟩
  have h₁ : z.im^(n-1)*z.im = a * z.re^m := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
    exact sub_eq_zero.mp heq
  have h₂ : z.re^(m-1)*z.re = z.re^m := by rw [← pow_succ,Nat.sub_add_cancel hm]
  simp only [one_mul,sub_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,
    imCLM_apply,reCLM_apply,hx,hy]
  convert! mul_pos (mul_pos ha (pow_pos hz' m)) hr' using 1
  linear_combination (n:ℝ)*q z*h₁ - a*(m:ℝ)*p z*h₂

end Corner
end Plane.Departure
