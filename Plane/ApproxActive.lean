import Plane.GateSmooth
import Plane.Speed

/-! # Smoothness and vanishing derivatives of the two cutoff terms -/
noncomputable section
namespace Plane.Approx
open Escape (coords Pt)
open Tame Pole Patch Filter Topology Metric
open Plane.Return.Cutoff (d)
open scoped ContDiff

private theorem real_flat {f : ℂ → ℝ} {p : Pt}
    (hf : ContDiff ℝ ∞ (fun z => (f z : ℂ))) (n : ℕ)
    (hz : iteratedFDeriv ℝ n (fun z => (f z : ℂ)) (coords.symm p) = 0) :
    iteratedFDeriv ℝ n (fun x => f (coords.symm x)) p = 0 := by
  let L := coords.symm.toContinuousLinearMap
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  change iteratedFDeriv ℝ n (Complex.reCLM ∘ ((fun z => (f z : ℂ)) ∘ L)) p = 0
  rw [Complex.reCLM.iteratedFDeriv_comp_left (hf.comp L.contDiff).contDiffAt hn,
    L.iteratedFDeriv_comp_right hf p hn]
  change iteratedFDeriv ℝ n (fun z => (f z : ℂ)) (L p) = 0 at hz
  rw [hz]
  ext
  simp

private theorem wave_regular : Regular (fun z => (Gate.wave z : ℂ)) := by
  simpa only [mul_one] using Gate.wave_regular (p := fun _ => 1) (good_const large _)
    (fun _ => analyticAt_const)

theorem wave_smooth : ContDiff ℝ ∞ (fun p : Pt => Gate.wave (coords.symm p)) :=
  Complex.reCLM.contDiff.comp (wave_regular.1.comp coords.symm.contDiff)

theorem wave_flat (n : ℕ) :
    iteratedFDeriv ℝ n (fun p : Pt => Gate.wave (coords.symm p)) 0 = 0 := by
  apply real_flat wave_regular.1
  rw [map_zero]
  exact wave_regular.2.1 n

variable {U : ℕ → ℕ → Prop} {H : Escape.Formula}

private theorem angular_regular (h : BandScore U H) (e : ℕ) :
    Regular (fun z => (Gate.term (H e) z : ℂ)) := by
  simpa only [mul_one] using Gate.angular_regular h e (p := fun _ => 1)
    (fun _ hr => good_const (Gate.bound hr) _)

theorem angular_smooth (h : BandScore U H) (e : ℕ) :
    ContDiff ℝ ∞ (fun p : Pt => Gate.term (H e) (coords.symm p)) :=
  Complex.reCLM.contDiff.comp ((angular_regular h e).1.comp coords.symm.contDiff)

private theorem angular_estimates (h : BandScore U H) (e : ℕ) :
    ∃ G : Space → ℂ, (∀ z ∈ Gate.active (H e), (Gate.term (H e) z : ℂ) = G (embed z)) ∧
      ∀ r, 2 ≤ r → Nonempty (Estimate (Gate.active (H e)) G r) := by
  obtain ⟨g,hg⟩ := Gate.sine h.syntax_ e
  have ht : Gate.Represents (fun x => H e (Gate.slope x) (Gate.T x)) g := hg
  refine ⟨Gate.B g, Gate.agrees ht, fun r hr => ?_⟩
  simpa only [mul_one] using Gate.estimate ht hr (h.nonneg e) (p := fun _ => 1)
    (good_const (Gate.bound hr) _)

private theorem outside_flat {f : ℂ → ℂ} {G : Space → ℂ} {S : Set ℂ}
    (h : ∀ z ∈ S, f z = G (embed z)) (hz : ∀ z ∉ S, f z = 0)
    (ha : ∀ r, 2 ≤ r → Nonempty (Estimate S G r)) (n : ℕ) :
    ∀ z ∉ S, iteratedFDeriv ℝ n f z = 0 := by
  induction n with
  | zero =>
    intro z hz'
    ext v
    rw [iteratedFDeriv_zero_apply,hz _ hz']
    rfl
  | succ n ih =>
    intro z hz'
    obtain ⟨a⟩ := ha (‖z‖ + 2) (by linarith [norm_nonneg z])
    have := C_pos
    have hd := a.boundary ih (D := C^(n+1) * (n.factorial:ℝ)) (m := a.k*n+a.d)
      (by positivity) (fun _ hy => a.derivatives h hy n) hz' (by linarith)
    ext v
    rw [iteratedFDeriv_succ_apply_left, hd.fderiv]
    rfl

theorem angular_flat (h : BandScore U H) (e : ℕ) (p : Pt)
    (hp : coords.symm p ∉ Gate.active (H e)) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => Gate.term (H e) (coords.symm x)) p = 0 := by
  obtain ⟨G,hg,ha⟩ := angular_estimates h e
  apply real_flat (angular_regular h e).1
  exact outside_flat (f := fun z => (Gate.term (H e) z : ℂ)) hg
    (fun z hz => by simp [Gate.inactive z hz]) ha n _ hp

theorem angular_eq (h : BandScore U H) (e : ℕ) (p : Pt)
    (hp : coords.symm p ∈ Gate.active (H e)) :
    (fun x => Gate.term (H e) (coords.symm x)) =ᶠ[𝓝 p]
      (fun x => d (Gate.T (coords.symm x)) * d (Gate.slope (coords.symm x) ^ 2) *
        d ((Gate.gap (H e) (coords.symm x))⁻¹)) := by
  obtain ⟨G,_,ha⟩ := angular_estimates h e
  let z := coords.symm p
  obtain ⟨a⟩ := ha (‖z‖ + 2) (by linarith [norm_nonneg z])
  have hw : z ∈ window (Gate.active (H e)) (‖z‖+2) := ⟨hp, by linarith⟩
  have hp' : 0 < a.U z := by linarith [a.large z hw]
  have ht : Tendsto coords.symm (𝓝 p) (𝓝 z) := coords.symm.continuous.continuousAt
  filter_upwards [ht.eventually (ball_mem_nhds z (show 0 < (a.U z ^ a.k)⁻¹ by positivity))]
    with x hx
  have hact := a.inside z hw hx
  have hy : 0 < 1 - H e ((coords.symm x).re / (coords.symm x).im)
      (1/‖coords.symm x‖^2) := hact.2
  rw [one_div] at hy
  simp only [Gate.term, Cutoff.Q, ite_eq_right hact.1, Plane.Return.Cutoff.χ,
    ite_eq_left hy, Gate.gap, Gate.slope, Gate.T, mul_assoc, one_div]

end Plane.Approx
