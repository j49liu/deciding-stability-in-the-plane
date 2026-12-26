import Plane.FoliateLiftRegion

/-! # Reduction to positive coordinates and backward trajectories -/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries Resolve Filter Topology BlowupLift
open BlowupJet (sign sign_ne orientation)
open Escape (coords)

def mirror (i j : Bool) (w : ℂ) : ℂ := ⟨sign i * w.re, sign j * w.im⟩

variable {b i j : Bool} {r : ℝ} {A : Jet} {F : Pt → Pt} {X : ℂ → ℂ}

@[simp] theorem sign_sq (i : Bool) (x : ℝ) : sign i * (sign i * x) = x := by
  cases i <;> simp [sign]

@[simp] theorem mirror_zero (i j : Bool) : mirror i j 0 = 0 := by
  apply Complex.ext <;> simp [mirror]

@[simp] theorem mirror_twice (i j : Bool) (w : ℂ) : mirror i j (mirror i j w) = w := by
  apply Complex.ext <;> simp [mirror]

@[simp] theorem mirror_eq_zero (i j : Bool) (w : ℂ) : mirror i j w = 0 ↔ w = 0 :=
  ⟨fun h => by rw [← mirror_twice i j w,h,mirror_zero],fun h => by rw [h,mirror_zero]⟩

theorem mirror_analytic (i j : Bool) (w : ℂ) : AnalyticAt ℝ (mirror i j) w :=
  analytic_pair (analyticAt_const.mul (Complex.reCLM.analyticAt _))
    (analyticAt_const.mul (Complex.imCLM.analyticAt _))

def conjugate (i j : Bool) (X : ℂ → ℂ) (w : ℂ) := mirror i j (X (mirror i j w))

theorem conjugate_analytic (i j : Bool) (h : AnalyticAt ℝ X 0) : AnalyticAt ℝ (conjugate i j X) 0 :=
  (mirror_analytic i j _).comp (h.comp_of_eq (mirror_analytic i j _) (mirror_zero i j))

@[simp] theorem conjugate_twice (i j : Bool) (X : ℂ → ℂ) :
    conjugate i j (conjugate i j X) = X := by
  funext w
  simp [conjugate]

theorem reflect_arc {z : ℝ → ℂ} {a : ℝ → ℝ} (i j : Bool) (h : Arc X z a) :
    Arc (conjugate i j X) (mirror i j ∘ z) a := by
  refine ⟨conjugate_analytic _ _ h.analytic,?_,?_⟩
  · simpa only [mirror_zero] using (mirror_analytic i j 0).continuousAt.tendsto.comp h.limit
  filter_upwards [h.regular] with t ht
  refine ⟨(mirror_eq_zero _ _ _).not.mpr ht.1,ht.2.1,ht.2.2.1,?_⟩
  simp only [Function.comp_apply,conjugate,mirror_twice]
  have he : a t • mirror i j (X (z t)) = mirror i j (a t • X (z t)) := by
    apply Complex.ext <;> simp [mirror,mul_left_comm]
  rw [he]
  exact deriv_pair ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.2.2.2).const_mul (sign i))
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht.2.2.2).const_mul (sign j))

def backward (F : Pt → Pt) (r : ℝ) (i j : Bool) := -(conjugate i j (r • complexify F))

theorem backward_analytic (hf : Expansion A F) (r : ℝ) (i j : Bool) :
    AnalyticAt ℝ (backward F r i j) 0 :=
  (conjugate_analytic i j (analyticAt_const.smul (named hf).analytic)).neg

theorem backward_zero (hr : r ≠ 0) (i j : Bool) (w : ℂ) :
    backward F r i j w = 0 ↔ F (coords (mirror i j w)) = 0 := by
  simp [backward,conjugate,complexify,hr]

theorem backward_alone (ha : Alone F) (hr : r ≠ 0) (i j : Bool) :
    ∀ᶠ w in 𝓝 0, backward F r i j w = 0 → w = 0 := by
  have ht : Tendsto (coords ∘ mirror i j) (𝓝 0) (𝓝 0) := by
    simpa using ((coords.analyticAt _).comp (mirror_analytic i j 0)).continuousAt.tendsto
  filter_upwards [ht.eventually ha] with w hw he
  simpa using hw ((backward_zero hr _ _ _).mp he)

theorem incoming_sector (hf : Expansion A F) (hr : r ≠ 0) :
    Incoming F r (region b i j) ↔
      Sector (-backward F r i j) (fun w => 0 < w.re ∧ (b = true → 0 < w.im)) := by
  rw [backward,neg_neg]
  constructor
  · rintro ⟨z,a,h,_,hp⟩
    refine ⟨_,_,reflect_arc i j (h.scaled hr),?_⟩
    filter_upwards [hp] with t ht
    refine ⟨?_,ht.2⟩
    rcases mul_pos_iff.mp ht.1 with ⟨hr,ha⟩|⟨hr,ha⟩
    · exact div_pos ha hr
    exact div_pos_of_neg_of_neg ha hr
  rintro ⟨z,a,h,hp⟩
  have hg := reflect_arc i j h
  rw [conjugate_twice] at hg
  have hh := hg.unscaled hr (named hf).analytic
  have he : ∀ᶠ t in atTop, 0 < r * (a t * r) ∧ region b i j ((mirror i j ∘ z) t) := by
    filter_upwards [hp] with t ht
    refine ⟨?_,?_⟩
    · rw [mul_left_comm,← sq]
      exact mul_pos ht.1 (sq_pos_of_ne_zero hr)
    simpa [region,mirror] using ht.2
  exact ⟨_,_,hh,hh.direction (he.mono fun _ ht => right_ne_zero_of_mul ht.2.1.ne'),he⟩

theorem incoming_singular (hf : Expansion A F) (hr : r ≠ 0) (hz : F 0 = 0) :
    Incoming F r (region b i j) ↔
      if b then Departure.Quadrant (backward F r i j) else Departure.Leaves (backward F r i j) := by
  have ha := (backward_analytic hf r i j).neg
  have h0 : (-backward F r i j) 0 = 0 := by simp [backward_zero hr,hz]
  rw [incoming_sector hf hr,sector_iff ha h0 (by simp),neg_neg]
  cases b <;> simp [Departure.Quadrant,Departure.Leaves]

end Plane.Foliate
