import Plane.GateComplex

/-! # Smoothness and all Gevrey orders of the elementary cutoff -/
noncomputable section
namespace Plane.Gate
open Tame Pole Patch Metric Filter Topology
open scoped ContDiff

def wave (x : ℂ) := if x = 0 then 0 else
  Plane.Return.Cutoff.d (T x) * Real.sin (T x)^2

theorem wave_regular {p : Space → ℂ} (hp : Controlled p)
    (ha : ∀ w, AnalyticAt ℂ p w) :
    Regular (fun x => (wave x : ℂ) * p (embed x)) := by
  let f (x : ℂ) := (wave x : ℂ) * p (embed x)
  let g (w : Space) := Complex.sin (reciprocal w) ^ 2 * p w
  have hg : Controlled g := Good.mul large (Good.pow large (Good.sin large reciprocal_good
    (fun z _ => by simp [real_T])) 2) hp
  let F (w : Space) := cut (reciprocal w) * g w
  have he (x : ℂ) (hx : x ≠ 0) : f x = F (embed x) := by
    simp only [f,wave,ite_eq_right hx,F,cut,real_T,g,Plane.Return.Cutoff.d]
    push_cast
    ring
  have hd (x : ℂ) (hx : x ≠ 0) : AnalyticAt ℂ F (embed x) := by
    have hr := analytic_reciprocal hx
    exact hr.cexp.neg.cexp.mul (((Complex.analyticAt_sin.comp hr).pow 2).mul (ha _))
  have hs (x : ℂ) (hx : x ≠ 0) : ContDiffAt ℝ ∞ f x := by
    have ht : AnalyticAt ℝ (F ∘ embed) x := (hd x hx).restrictScalars.comp (embed.analyticAt _)
    exact ht.contDiffAt.congr_of_eventuallyEq ((eventually_ne_nhds hx).mono fun y hy => he _ hy)
  have hb (v : ℝ) (hv : 2 ≤ v) (w : ℂ) (hw : ‖w - ((v-1:ℝ):ℂ)‖ ≤ 1/4) :
      ‖cut w‖ ≤ Real.exp 1 * Gevrey.damping (1/4) v := by
    refine (cut_control hw).trans ?_
    rw [Gevrey.damping,← Real.exp_add,Real.exp_le_exp]
    have hh := Real.exp_le_exp.mpr (show 1/4*v ≤ v-1-1/4 by linarith)
    linarith
  obtain ⟨hr,hz,hc⟩ := damped (f := f) (d := cut) hg he
    (fun _ => analyticAt_id.cexp.neg.cexp) one_le_two hb (by simp [f,wave]) hs
  exact ⟨hr,hz,hc.onCompact he hd⟩

variable {U : ℕ → ℕ → Prop} {H : Escape.Formula}

theorem angular_regular (h : BandScore U H) (e : ℕ) {p : Space → ℂ}
    (hp : ∀ r, 2 ≤ r → GoodAt (H e) r p) :
    Regular (fun x => (term (H e) x : ℂ) * p (embed x)) := by
  obtain ⟨g,hg⟩ := sine h.syntax_ e
  have ht : Represents (fun x => H e (slope x) (T x)) g := hg
  exact extension (G := fun w => B g w * p w) (S := active (H e))
    (fun x hx => by rw [agrees ht x hx]) (fun x hx => by simp [inactive _ hx])
    (fun hx => hx.1 rfl) (fun r hr => estimate ht hr (h.nonneg e) (hp r hr))

theorem split (H : Formula) (x : ℂ) : Cutoff.coeff H x = wave x + term H x := by
  by_cases hx : x = 0
  · subst x
    simp [Cutoff.coeff,wave,term,Cutoff.Q]
  · simp only [Cutoff.coeff,ite_eq_right hx,wave,term,T,mul_add]

theorem regular (h : BandScore U H) (e : ℕ) {p : Space → ℂ} (hp : Controlled p)
    (ha : ∀ w, AnalyticAt ℂ p w) (hr : ∀ r, 2 ≤ r → GoodAt (H e) r p) :
    Regular (fun x => (Cutoff.coeff (H e) x : ℂ) * p (embed x)) := by
  obtain ⟨h1,hz1,hg1⟩ := wave_regular hp ha
  obtain ⟨h2,hz2,hg2⟩ := angular_regular h e hr
  simp only [split,Complex.ofReal_add,add_mul]
  refine ⟨h1.add h2,fun n => ?_,hg1.add hg2 h1 h2⟩
  have hj : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hd := iteratedFDeriv_add (h1.of_le hj) (h2.of_le hj)
  simpa only [Pi.add_apply,hz1,hz2,add_zero] using! congrFun hd 0

theorem smooth (h : BandScore U H) (e : ℕ) : ContDiff ℝ ∞ (Cutoff.coeff (H e)) := by
  have hs := (regular h e (p := fun _ => 1) (good_const large _)
    (fun _ => analyticAt_const) (fun _ hr => good_const (bound hr) _)).1
  simpa [Function.comp_def] using Complex.reCLM.contDiff.comp hs

theorem perturbation (h : BandScore U H) (e : ℕ) :
    Regular (fun x => (Cutoff.coeff (H e) x : ℂ) * x) := by
  have he (x : ℂ) : R (embed x) = x := Complex.re_add_im x
  simpa only [he] using regular h e r_good analytic_R (fun _ hr => variable_R hr)

end Plane.Gate
