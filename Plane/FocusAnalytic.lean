import Plane.FocusTube

/-! # Analytic displacement and finiteness of periodic orbits

We prove analytic dependence at inverse squared radius zero as well as
at positive radii. No extension of the original field through infinity
is required.
-/

noncomputable section
namespace Plane.Return.Focus
open Set Real Filter Topology

def carg (w : ℂ × ℂ) := w.2 * Complex.cos (2*w.1)
def camp (g : ℂ → ℂ) (w : ℂ × ℂ) := Complex.exp (w.2 * (g (carg w) - 4))
def cdrift (g : Bool → ℂ → ℂ) (w : ℂ × ℂ) := 2*w.2*(camp (g true) w - camp (g false) w)

variable {R : Bool → ℝ → ℝ} {g : Bool → ℂ → ℂ}

lemma carg_real (t u : ℝ) : carg (t,u) = ↑(u * cos (2*t)) := by
  simp [carg,Complex.ofReal_cos]

lemma cdrift_real (he : ∀ j, ∀ x : ℝ, g j x = ↑(R j x)) (t u : ℝ) :
    cdrift g (t,u) = ↑(drift (R true) (R false) u t) := by
  simp only [cdrift,camp,carg_real,he,drift,amp]
  push_cast
  rfl

theorem camp_analytic {f : ℂ → ℂ} (ha : ∀ x : ℝ, AnalyticAt ℂ f (x:ℂ)) (t u : ℝ) :
    AnalyticAt ℂ (camp f) ((t:ℂ),(u:ℂ)) := by
  have hc : AnalyticAt ℂ carg ((t:ℂ),(u:ℂ)) :=
    analyticAt_snd.fun_mul (Complex.analyticAt_cos.comp (analyticAt_const.fun_mul analyticAt_fst))
  have hf : AnalyticAt ℂ f (carg (t,u)) := by rw [carg_real]; exact ha _
  exact (analyticAt_snd.fun_mul ((hf.comp hc).fun_sub analyticAt_const)).cexp

theorem cdrift_analytic (ha : ∀ j, ∀ x : ℝ, AnalyticAt ℂ (g j) (x:ℂ)) (t u : ℝ) :
    AnalyticAt ℂ (cdrift g) ((t:ℂ),(u:ℂ)) :=
  (analyticAt_const.fun_mul analyticAt_snd).fun_mul
    ((camp_analytic (ha true) t u).fun_sub (camp_analytic (ha false) t u))

namespace Model

variable (h : Model R)

theorem V_zero : h.V 0 = fun _ => 0 := by
  obtain ⟨u,he,_⟩ := h.formula 0
  funext t
  simp [V,U,he]

theorem V_start (u : ℝ) (hu : 0 ≤ u) : h.V u 0 = u := by
  rcases hu.eq_or_lt with rfl|hu
  · rw [h.V_zero]
  exact (h.V_turn true hu).start

theorem V_deriv (u : ℝ) (hu : 0 ≤ u) (t : ℝ) (ht : t ∈ Icc 0 (2*π)) :
    HasDerivAt (h.V u) (drift (R true) (R false) (h.V u t) t) t := by
  rcases hu.eq_or_lt with rfl|hu
  · rw [h.V_zero]
    simpa [drift] using (hasDerivAt_const t (0:ℝ))
  simpa using (h.V_turn true hu).equation t ht

theorem displacement_extension
    (ha : ∀ j, ∃ f : ℂ → ℂ, (∀ x : ℝ, f x = ↑(R j x)) ∧
      ∀ x : ℝ, AnalyticAt ℂ f (x:ℂ)) :
    ∃ Q : ℝ → ℝ, AnalyticOnNhd ℝ Q (Ici 0) ∧ ∀ u > 0, Q u = h.V u (2*π) := by
  choose g he hg using ha
  let F (y t : ℝ) : ℂ := h.V y t
  have hd (y : ℝ) (hy : 0 ≤ y) (t : ℝ) (ht : t ∈ Icc 0 (2*π)) :
      HasDerivAt (F y) (Disk.timeSlice (cdrift g) t (F y t)) t := by
    rw [Disk.timeSlice,show F y t = ((h.V y t):ℂ) from rfl,cdrift_real he]
    exact (h.V_deriv y hy t ht).ofReal_comp
  refine Disk.extend (X := fun y => h.V y (2*π)) (fun u hu => ?_)
  exact Disk.propagate (F := F) (g := cdrift g) (b := 2*π) two_pi_pos.le hu hd (fun t _ => cdrift_analytic hg t (h.V u t))
    (fun y hy => by simp [F,h.V_start y hy])

end Model

variable {p : ℕ → Bool} {S H : Bool → ℝ → ℝ} {i : Bool}

theorem Scores.finite_periodic (hs : Scores p S H) (hc : ContDiff ℝ 1 (coeff (score S H)))
    (hp : ∀ᶠ n in atTop, p n = i)
    (ha : ∀ j, ∃ g : ℂ → ℂ, (∀ x : ℝ, g x = ↑(score S H j x)) ∧
      ∀ x : ℝ, AnalyticAt ℂ g (x:ℂ)) :
    {C | Periodic (hs.model hc).flow C}.Finite := by
  obtain ⟨Q,hQ,he⟩ := (hs.model hc).displacement_extension ha
  exact hs.finite_of_analytic hc hp hQ he

end Plane.Return.Focus
