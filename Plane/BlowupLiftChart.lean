import Plane.BlowupLiftDirection

/-! # The two centered charts and their differential equations -/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology

/-- Exchange the two original coordinates in the vertical chart. -/
def orient (s : Bool) (w : ℂ) := if s then Complex.mk w.im w.re else w

@[simp] theorem orient_twice (s : Bool) (w : ℂ) : orient s (orient s w) = w := by
  cases s <;> rfl
@[simp] theorem orient_zero (s : Bool) : orient s 0 = 0 := by cases s <;> rfl
@[simp] theorem orient_ne (s : Bool) (w : ℂ) : orient s w ≠ 0 ↔ w ≠ 0 := by
  exact ⟨fun h he => h (by rw [he,orient_zero]),
    fun h he => h (by rw [← orient_twice s w,he,orient_zero])⟩
@[simp] theorem orient_smul (s : Bool) (r : ℝ) (w : ℂ) :
    orient s (r • w) = r • orient s w := by
  cases s <;> apply Complex.ext <;> simp [orient]
@[simp] theorem norm_orient (s : Bool) (w : ℂ) : ‖orient s w‖ = ‖w‖ := by
  cases s
  · rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [Complex.sq_norm,Complex.normSq_apply,orient,add_comm]

theorem analytic_orient (s : Bool) (w : ℂ) : AnalyticAt ℝ (orient s) w := by
  cases s
  · exact analyticAt_id
  exact analytic_pair (Complex.imCLM.analyticAt _) (Complex.reCLM.analyticAt _)

theorem deriv_orient (s : Bool) {z : ℝ → ℂ} {w : ℂ} {t : ℝ} (h : HasDerivAt z w t) :
    HasDerivAt (fun v => orient s (z v)) (orient s w) t := by
  cases s
  · exact h
  exact deriv_pair (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h)
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h)

def field (s : Bool) (F : ℂ → ℂ) (w : ℂ) := orient s (F (orient s w))

variable {z : ℝ → ℂ} {F : ℂ → ℂ} {a : ℝ → ℝ} {c : ℝ}

theorem Arc.oriented (h : Arc F z a) (s : Bool) :
    Arc (field s F) (fun t => orient s (z t)) a where
  analytic := (analytic_orient _ _).comp
    ((show AnalyticAt ℝ F (orient s 0) by rw [orient_zero]; exact h.analytic).comp
      (analytic_orient s 0))
  limit := by
    simpa [Function.comp_def] using
      (analytic_orient s 0).continuousAt.tendsto.comp h.limit
  regular := by
    filter_upwards [h.regular] with t ht
    exact ⟨(orient_ne ..).mpr ht.1,ht.2.1,ht.2.2.1,by
      simpa only [field,orient_twice,orient_smul] using deriv_orient s ht.2.2.2⟩

def horizontal (c : ℝ) (q : ℂ) := Complex.mk q.re (q.re * (q.im + c))
def up (c : ℝ) (w : ℂ) := Complex.mk w.re (w.im / w.re - c)
def numerator (c : ℝ) (F : ℂ → ℂ) (q : ℂ) :=
  let p := F (horizontal c q)
  Complex.mk (q.re * p.re) (p.im - (q.im+c)*p.re)

@[simp] theorem horizontal_zero (c : ℝ) : horizontal c 0 = 0 := by
  apply Complex.ext <;> simp [horizontal]

@[simp] theorem horizontal_up (c : ℝ) {w : ℂ} (h : w.re ≠ 0) : horizontal c (up c w) = w := by
  apply Complex.ext <;> simp [horizontal,up]
  field_simp

@[simp] theorem up_horizontal (c : ℝ) {w : ℂ} (h : w.re ≠ 0) : up c (horizontal c w) = w := by
  apply Complex.ext <;> simp [horizontal,up,h]

theorem analytic_horizontal (c : ℝ) (w : ℂ) : AnalyticAt ℝ (horizontal c) w :=
  analytic_pair (Complex.reCLM.analyticAt _)
    ((Complex.reCLM.analyticAt _).mul ((Complex.imCLM.analyticAt _).add analyticAt_const))

theorem analytic_numerator (c : ℝ) (h : AnalyticAt ℝ F 0) :
    AnalyticAt ℝ (numerator c F) 0 := by
  have hp := (show AnalyticAt ℝ F (horizontal c 0) by simpa).comp (analytic_horizontal c 0)
  have hr := (Complex.reCLM.analyticAt _).comp hp
  exact analytic_pair ((Complex.reCLM.analyticAt _).mul hr)
    (((Complex.imCLM.analyticAt _).comp hp).sub
      (((Complex.imCLM.analyticAt _).add analyticAt_const).mul hr))

theorem deriv_up (c : ℝ) {t : ℝ} (hn : (z t).re ≠ 0)
    (hd : HasDerivAt z (a t • F (z t)) t) :
    HasDerivAt (fun s => up c (z s))
      ((a t / (z t).re) • numerator c F (up c (z t))) t := by
  have hx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hy := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hh := deriv_pair hx ((hy.div hx hn).sub_const c)
  convert! hh using 1
  apply Complex.ext <;> simp [numerator,horizontal_up c hn] <;> simp [up] <;> field_simp

theorem Arc.lift (h : Arc F z a) (hn : ∀ᶠ t in atTop, (z t).re ≠ 0)
    (hs : Tendsto (fun t => (z t).im / (z t).re) atTop (𝓝 c)) :
    Arc (numerator c F) (fun t => up c (z t)) (fun t => a t / (z t).re) where
  analytic := analytic_numerator c h.analytic
  limit := by
    have hi := hs.sub_const c
    have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp h.re
    have hv := Complex.continuous_ofReal.continuousAt.tendsto.comp hi
    simpa [up,Complex.mk_eq_add_mul_I,Function.comp_def] using hr.add (hv.mul_const Complex.I)
  regular := by
    filter_upwards [h.regular,h.cont_re,hn] with t ht hc he
    refine ⟨?_,div_ne_zero ht.2.1 he,ht.2.2.1.div hc he,deriv_up c he ht.2.2.2⟩
    exact fun h => he (congrArg Complex.re h)

end Plane.BlowupLift
