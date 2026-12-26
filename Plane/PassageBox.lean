import Plane.PassageOrder
import Plane.PoleRaysSplice
import Plane.FlowAnnulus

/-! # A local analytic inverse for transverse coordinate and elapsed time -/
noncomputable section
namespace Plane.Passage
open Plane.Transverse Plane.Evolution Set Filter Topology Complex

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x : ℂ}

def signed (f b : Evolution ℂ) (p : ℂ × ℝ) := splice b f p.1 p.2

def AnalyticFlow (f b : Evolution ℂ) :=
  ∀ x : ℂ, ∀ t : ℝ, 0 ≤ t → AnalyticAt ℝ (signed f b) (x,t)

def dir (F : ℂ → ℂ) (x : ℂ) := (I / F x)⁻¹
def line (F : ℂ → ℂ) (x : ℂ) (r : ℝ) := x + r • dir F x

@[simp] theorem origin (F : ℂ → ℂ) (x : ℂ) : line F x 0 = x := by simp [line]

theorem analytic_line (F : ℂ → ℂ) (x : ℂ) : AnalyticAt ℝ (line F x) 0 :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem segment (hc : Continuous F) (hz : F x ≠ 0) :
    ∃ C : Chart F x, ∀ᶠ r in 𝓝 (0:ℝ), line F x r ∈ C.carrier := by
  let c := I / F x
  have hn : c ≠ 0 := div_ne_zero I_ne_zero hz
  let φ (y : ℂ) := c * (y-x)
  let speed (y : ℂ) := (c * F y).im
  have hφ (r : ℝ) : φ (line F x r) = (r:ℂ) := by
    change c * (x + r • c⁻¹ - x) = _
    rw [add_sub_cancel_left,real_smul,mul_left_comm,mul_inv_cancel₀ hn,mul_one]
  have hs : Continuous speed := by unfold speed; fun_prop
  have hy : 1/2 < speed (line F x 0) := by
    rw [origin,show speed x = I.im from congrArg im (div_mul_cancel₀ I hz)]
    norm_num
  obtain ⟨δ,hδ,hv⟩ := Metric.eventually_nhds_iff.mp
    ((hs.continuousAt.comp (analytic_line F x).continuousAt).eventually (lt_mem_nhds hy))
  have hh (y : ℂ) (hy : (φ y).im = 0) (hr : (φ y).re ∈ Ioo (-δ) δ) :
      1/2 < speed y := by
    have he : line F x (φ y).re = y := by
      suffices h : line F x (φ y).re - x = y - x from sub_left_inj.mp h
      apply mul_left_cancel₀ hn
      exact (hφ _).trans (Complex.ext rfl hy.symm)
    have h := hv (show dist (φ y).re 0 < δ by rw [Real.dist_eq,sub_zero,abs_lt];exact hr)
    rwa [Function.comp_apply,he] at h
  let C : Chart F x :=
    ⟨φ,speed,-δ,δ,by linarith,by simp [φ,hδ],by unfold φ;fun_prop,
      fun _ _ h => sub_left_inj.mp (mul_left_cancel₀ hn h),hs,hh,
      fun γ t hd => imCLM.hasFDerivAt.comp_hasDerivAt t ((hd.sub_const x).const_mul c)⟩
  refine ⟨C,?_⟩
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hδ) hδ] with r hr
  change (φ (line F x r)).im = 0 ∧ (φ (line F x r)).re ∈ Ioo (-δ) δ
  rw [hφ]
  exact ⟨rfl,hr⟩

def box (f b : Evolution ℂ) (F : ℂ → ℂ) (x z : ℂ) :=
  signed f b (line F x z.re,z.im)

@[simp] theorem box_zero (f b : Evolution ℂ) (F : ℂ → ℂ) (x : ℂ) : box f b F x 0 = x := by
  simp [box,signed,splice,f.start]

theorem inverse (ha : AnalyticFlow f b) (hr : f.Reverses b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (hd : f.Solves F) (hz : F x ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (⇑e) = box f b F x ∧ (0:ℂ) ∈ e.source ∧
      AnalyticAt ℝ e.symm x := by
  let G := box f b F x
  have hG : AnalyticAt ℝ G 0 := by
    have h : AnalyticAt ℝ (signed f b) (line F x (0:ℂ).re,(0:ℂ).im) := by
      simpa using ha x 0 le_rfl
    have hl : AnalyticAt ℝ (line F x) (reCLM 0) := analytic_line F x
    have h' : AnalyticAt ℝ (fun z : ℂ => (line F x z.re,z.im)) 0 :=
      (hl.comp (f := reCLM) (reCLM.analyticAt 0)).prod (imCLM.analyticAt _)
    exact h.comp (f := fun z : ℂ => (line F x z.re,z.im)) h'
  let A := fderiv ℝ G 0
  have h₁ : A 1 = dir F x := by
    have h : HasFDerivAt G A (ofRealCLM 0) := by simpa using hG.hasStrictFDerivAt.hasFDerivAt
    have h' := h.comp_hasDerivAt 0 ofRealCLM.hasFDerivAt.hasDerivAt
    have hl : HasDerivAt (line F x) (dir F x) 0 := by
      simpa only [one_smul,line] using! ((hasDerivAt_id' (0:ℝ)).smul_const (dir F x)).const_add x
    have he : G ∘ ofRealCLM = line F x := by funext r; simp [G,box,signed,splice,f.start]
    rw [he] at h'
    exact h'.unique hl
  have h₂ : A I = F x := by
    let k := fun t : ℝ => t • I
    have h : HasFDerivAt G A (k 0) := by simpa [k] using hG.hasStrictFDerivAt.hasFDerivAt
    have h' := h.comp_hasDerivAt 0 (show HasDerivAt k I 0 by
      simpa only [one_smul,k] using! (hasDerivAt_id' (0:ℝ)).smul_const I)
    have he : G ∘ k = splice b f x := by funext t; simp [G,box,signed,k,real_smul]
    rw [he] at h'
    have hh := Pole.velocity (x := x) hr.symm hf hb hd 0
    rw [show splice b f x 0 = x by simp [splice,f.start]] at hh
    exact h'.unique hh
  have hn : dir F x ≠ 0 := inv_ne_zero (div_ne_zero I_ne_zero hz)
  have hm (z : ℂ) : A z = z * dir F x := by
    have he : z = z.re • (1:ℂ) + z.im • I := by simp [real_smul]
    have hi : I * dir F x = F x := by rw [dir,inv_div];field_simp
    conv_lhs => rw [he,map_add,map_smul,map_smul,h₁,h₂,← hi]
    conv_rhs => rw [he,add_mul]
    simp only [smul_mul_assoc,one_mul]
  let L := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr (show Function.Injective A from fun z w h =>
      mul_right_cancel₀ hn ((hm z).symm.trans (h.trans (hm w)))))
    (LinearMap.range_eq_top.mpr (show Function.Surjective A from fun z =>
      ⟨z / dir F x, (hm _).trans (div_mul_cancel₀ _ hn)⟩))
  have hd' : HasStrictFDerivAt G L.toContinuousLinearMap 0 := hG.hasStrictFDerivAt
  let e := hd'.toOpenPartialHomeomorph G
  have hs : (0:ℂ) ∈ e.source := hd'.mem_toOpenPartialHomeomorph_source
  refine ⟨e,rfl,hs,?_⟩
  have he : e 0 = x := box_zero _ _ _ _
  rw [← he]
  exact e.analyticAt_symm' hs hG hd'.hasFDerivAt.fderiv

end Plane.Passage
