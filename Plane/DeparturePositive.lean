import Plane.DepartureFaces

/-!
# Positive normal eigenvalue

Use a polynomial barrier y^k − x with k = 2 or k = 4, choosing k to
avoid resonance. Differentiation along the single curve (y^k,y)
gives the transverse estimate on both faces.
-/

noncomputable section
namespace Plane.Departure
open Complex Filter Topology

variable {F : ℂ → ℂ} {p : ℂ → ℝ}

private theorem powers {a β : ℝ} (ha : 0 < a) :
    ∃ k : ℕ, 1 < k ∧ Even k ∧ (k:ℝ)*β-a ≠ 0 := by
  by_cases h : 2*β-a = 0
  · exact ⟨4,by decide,by decide,by push_cast; linarith⟩
  exact ⟨2,by decide,by decide,by simpa using h⟩

def face (k : ℕ) (y : ℝ) : ℂ := ⟨y^k,y⟩

theorem face_deriv {k : ℕ} (hk : 1 < k) : HasDerivAt (face k) I 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).fun_pow k).ofReal_comp).add
    ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I)
  have he (y : ℝ) : (↑(y^k) : ℂ) + y*I = face k y := re_add_im (face k y)
  simpa only [Pi.add_def,he,zero_pow (show k-1 ≠ 0 by omega),mul_zero,zero_mul,
    ofReal_zero,ofReal_one,one_mul,zero_add] using hd

theorem positive (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hx : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hp : ContinuousAt p 0) (ha : 0 < p 0)
    (hQ : DifferentiableAt ℝ (fun z => (F z).im) 0) : Leaves F := by
  let D := fderiv ℝ (fun z => (F z).im) 0
  obtain ⟨k,hk,he,hne⟩ := powers (β := D I) ha
  have hk' : k ≠ 0 := by omega
  let g (z : ℂ) := z.im ^ k - z.re
  have hg : Continuous g := by unfold g; fun_prop
  have hK : IsCompact (portion g 1) := by
    apply compact_of_bound hg (M := 1)
    intro z hz'
    rw [← pow_le_pow_iff_left₀ (abs_nonneg _) zero_le_one hk',he.pow_abs,one_pow]
    exact (sub_nonpos.mp hz'.2.2).trans hz'.2.1
  have ht (z : ℂ) (hx' : z.re = 0) (hg' : g z ≤ 0) : z = 0 := by
    apply Complex.ext hx'
    have hw : |z.im|^k ≤ 0^k := by
      rw [he.pow_abs,zero_pow hk']
      exact (sub_nonpos.mp hg').trans_eq hx'
    exact abs_nonpos_iff.mp ((pow_le_pow_iff_left₀ (abs_nonneg _) le_rfl hk').mp hw)
  have hin (x : ℝ) (hx' : 0 < x) : g ⟨x,0⟩ < 0 := by
    simpa [g,zero_pow hk'] using hx'
  refine of_faces hf hz hg hK ht (ψ := fun _ => 0) continuous_const rfl hin hne ?_
  let u (y : ℝ) := (F (face k y)).im
  have h0 : face k 0 = 0 := Complex.ext (zero_pow hk') rfl
  have hd : HasDerivAt u (D I) 0 := by
    have h' : HasFDerivAt (fun z => (F z).im) D (face k 0) := by
      rw [h0]
      exact hQ.hasFDerivAt
    exact h'.comp_hasDerivAt _ (face_deriv hk)
  let b := (k:ℝ)*D I - p 0
  have hb : 0 < b*b := mul_self_pos.mpr hne
  have hh := ((hd.tendsto_slope.const_mul (k:ℝ)).sub
    ((hp.tendsto.comp (show Tendsto (face k) (𝓝 0) (𝓝 0) by
      simpa [h0] using (face_deriv hk).continuousAt.tendsto)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ)))).const_mul b
  have ht' := eventually_nhdsWithin_iff.mp (hh.eventually (lt_mem_nhds hb))
  have hy : Tendsto im (𝓝 (0:ℂ)) (𝓝 0) := continuous_im.continuousAt
  filter_upwards [hx,hp.eventually (lt_mem_nhds ha),hy.eventually ht'] with z hP hp' hsign
  intro hpos _
  refine ⟨by rw [hP]; exact mul_pos hpos hp',fun heq => ?_⟩
  have heq' : z.im^k = z.re := sub_eq_zero.mp heq
  have hy' : z.im ≠ 0 := fun hy0 => hpos.ne (by rw [← heq',hy0,zero_pow hk'])
  have hez : face k z.im = z := Complex.ext heq' rfl
  have hm : 0 < b * ((k:ℝ)*((F z).im/z.im) - p z) := by
    simpa [slope_def_field,u,hez,h0,hz] using hsign hy'
  refine ⟨_,(imCLM.hasFDerivAt.pow k).sub reCLM.hasFDerivAt,?_⟩
  change 0 < b * _
  simp only [sub_apply,smul_apply,smul_eq_mul,
    nsmul_eq_mul,imCLM_apply,reCLM_apply,hP]
  convert! mul_pos hpos hm using 1
  have hpow : z.im^(k-1)*z.im = z.re := by rw [← pow_succ,Nat.sub_add_cancel hk.le,heq']
  rw [← hpow]
  field_simp

end Plane.Departure
