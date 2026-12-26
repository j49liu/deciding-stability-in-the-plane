import Plane.BlowupLiftChart

/-!
# Existence of the next endpoint

The sign in the vertical chart is included in both the adjugate and
the determinant. Cancelling these two signs gives the same slope
differential equation in both charts.
-/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology

structure Chart where
  swap : Bool
  center : ℝ

namespace Chart

def project (p : Chart) (q : ℂ) := orient p.swap (horizontal p.center q)
def lift (p : Chart) (w : ℂ) := up p.center (orient p.swap w)
def adj (p : Chart) (F : ℂ → ℂ) (q : ℂ) :=
  if p.swap then -numerator p.center (field true F) q else numerator p.center (field false F) q
def det (p : Chart) (q : ℂ) := if p.swap then -q.re else q.re
def weight (p : Chart) (z : ℝ → ℂ) (a : ℝ → ℝ) (t : ℝ) :=
  a t / p.det (p.lift (z t))

def Meets (p : Chart) (z : ℝ → ℂ) :=
  (∀ᶠ t in atTop, (p.lift (z t)).re ≠ 0) ∧ Tendsto (p.lift ∘ z) atTop (𝓝 0)

@[simp] theorem project_zero (p : Chart) : p.project 0 = 0 := by simp [project]

theorem analytic_project (p : Chart) (w : ℂ) : AnalyticAt ℝ p.project w :=
  (analytic_orient _ _).comp (analytic_horizontal p.center w)

theorem project_lift (p : Chart) {w : ℂ} (h : (p.lift w).re ≠ 0) :
    p.project (p.lift w) = w := by
  change (orient p.swap w).re ≠ 0 at h
  simp only [project,lift,horizontal_up p.center h,orient_twice]

theorem lift_project (p : Chart) {w : ℂ} (h : w.re ≠ 0) :
    p.lift (p.project w) = w := by
  simp only [project,lift,orient_twice,up_horizontal p.center h]

theorem Meets.projection {p : Chart} {z : ℝ → ℂ} (h : p.Meets z) :
    p.project ∘ p.lift ∘ z =ᶠ[atTop] z := h.1.mono fun _ h => p.project_lift h

theorem adj_deriv (p : Chart) {z : ℝ → ℂ} {t : ℝ} {F : ℂ → ℂ} {a : ℝ → ℝ}
    (ht : (p.lift (z t)).re ≠ 0) (hd : HasDerivAt z (a t • F (z t)) t) :
    HasDerivAt (p.lift ∘ z) (p.weight z a t • p.adj F (p.lift (z t))) t := by
  have hh := deriv_orient p.swap hd
  rw [orient_smul] at hh
  have hv : HasDerivAt (fun s => orient p.swap (z s))
      (a t • field p.swap F (orient p.swap (z t))) t := by
    simpa only [field,orient_twice] using hh
  have hg := deriv_up p.center (z := fun s => orient p.swap (z s)) ht hv
  rcases p with ⟨s,c⟩
  cases s
  · exact hg
  simpa only [weight,det,lift,up,adj,ite_true,div_neg,neg_smul,smul_neg,neg_neg,
    Function.comp_def] using hg

end Chart

variable {z : ℝ → ℂ} {F : ℂ → ℂ} {a : ℝ → ℝ} {p : Chart}

theorem Arc.meets (h : Arc F z a) (hd : Directed z) : ∃ p : Chart, p.Meets z := by
  obtain ⟨w,hw,ht⟩ := hd
  obtain ⟨s,hs⟩ : ∃ s : Bool, (orient s w).re ≠ 0 := by
    by_cases he : w.re = 0
    · exact ⟨true,fun h => (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)) (Complex.ext he h)⟩
    exact ⟨false,he⟩
  have hv : Tendsto (fun t => NormedSpace.normalize (orient s (z t))) atTop
      (𝓝 (orient s w)) := by
    simpa only [Function.comp_def,NormedSpace.normalize,orient_smul,norm_orient] using
      (analytic_orient s w).continuousAt.tendsto.comp ht
  obtain ⟨hn,hslope⟩ := slope hv hs
  exact ⟨⟨s,(orient s w).im / (orient s w).re⟩,hn,((h.oriented s).lift hn hslope).limit⟩

theorem Arc.transform (h : Arc F z a) (hp : p.Meets z) :
    Arc (p.adj F) (p.lift ∘ z) (p.weight z a) where
  analytic := by
    rcases p with ⟨s,c⟩
    cases s
    · exact analytic_numerator c (h.oriented false).analytic
    exact (analytic_numerator c (h.oriented true).analytic).neg
  limit := hp.2
  regular := by
    filter_upwards [h.regular,hp.1] with t ht hn
    have hd : p.det (p.lift (z t)) ≠ 0 := by unfold Chart.det; split <;> simp [hn]
    refine ⟨fun he => hn (congrArg Complex.re he),div_ne_zero ht.2.1 hd,?_,
      p.adj_deriv hn ht.2.2.2⟩
    apply ht.2.2.1.div _ hd
    have hh := Complex.continuous_re.continuousAt.comp
      (deriv_orient p.swap ht.2.2.2).continuousAt
    unfold Chart.det
    split
    · exact hh.neg
    · exact hh

theorem Arc.step (h : Arc F z a) (hd : Directed z) :
    ∃ p : Chart, p.Meets z ∧ Arc (p.adj F) (p.lift ∘ z) (p.weight z a) ∧
      Directed (p.lift ∘ z) := by
  obtain ⟨p,hp⟩ := h.meets hd
  exact ⟨p,hp,h.transform hp,(h.transform hp).direction hp.1⟩

end Plane.BlowupLift
