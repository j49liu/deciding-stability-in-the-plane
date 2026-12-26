import Plane.CircuitTerminal
import Plane.FoliateScan

/-! # Every exceptional curve in an incident sector is invariant -/
noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology BlowupJet BlowupLift Set

variable {F G : Pt → Pt} {A : Jet} {b s i j u : Bool} {P : ℂ → Prop}
  {c : ℝ} {m : ℕ} {M : Bool → ℝ → ℕ} {H : Bool → ℝ → Pt → Pt}

theorem Quiet.step (hq : Quiet F P) (hf : Expansion A F) (hs : Step A F s c m G)
    (u : Bool) {Q : ℂ → Prop}
    (hp : ∀ᶠ w in 𝓝 (0:ℂ), Q w → projected s c u P w) : Quiet G Q := by
  intro r hr h
  have ho : orientation s u m ≠ 0 :=
    mul_ne_zero (sign_ne _) (pow_ne_zero _ (sign_ne _))
  apply hq (r / orientation s u m) (div_ne_zero hr ho)
  apply hs.up (b := u) hf
  rw [div_mul_cancel₀ r ho]
  obtain ⟨z,a,hz,hd,hh⟩ := h
  refine ⟨z,a,hz,hd,?_⟩
  filter_upwards [hh,hz.limit.eventually hp] with t ht hh
  exact ⟨ht.1,hh ht.2⟩

theorem Quiet.incident (hq : Quiet F (region b i j)) (hf : Expansion A F)
    (hs : Step A F s c m G) (hc : s = true → c = 0) (hu : compatible b i j s c u) :
    Quiet G (region (old b s c) u (retained i j s u)) :=
  hq.step hf hs u ((projected_region hc).mono fun _ h h' => h.mpr ⟨hu,h'⟩)

private theorem holds (b i j s : Bool) (c : ℝ) (hc : 0 < sign i * sign j * c) :
    ∀ᶠ w in 𝓝 (0:ℂ), region false (if s then j else i) false w →
      projected s c (if s then j else i) (region b i j) w := by
  have h : ContinuousAt (fun w : ℂ => sign i * sign j * (w.im+c)) 0 := by fun_prop
  filter_upwards [h.tendsto.eventually (lt_mem_nhds (by simpa using hc))] with w hw hp
  refine ⟨hp.1,?_⟩
  cases s
  · refine ⟨hp.1,fun _ => ?_⟩
    change 0 < sign j * (w.re * (w.im+c))
    have ht : 0 < sign i * w.re := hp.1
    convert mul_pos ht hw using 1
    cases i <;> cases j <;> norm_num [sign] <;> ring
  · refine ⟨?_,fun _ => hp.1⟩
    change 0 < sign i * (w.re * (w.im+c))
    have ht : 0 < sign j * w.re := hp.1
    convert mul_pos ht hw using 1
    cases i <;> cases j <;> norm_num [sign] <;> ring

theorem Quiet.invariant (hq : Quiet F (region b i j)) (hf : Expansion A F) (ha : Alone F)
    (hs : ∀ s c, Step A F s c (M s c) (H s c)) (s : Bool) (c : ℝ) :
    Inv (child A s c (M s c)) false := by
  obtain ⟨d,ho⟩ := order_exists (leading_nontrivial (hs s c).leading)
  have hl := (hs s c).leading
  apply (new_inv_iff hl ho).mpr
  rcases hl.branch ho with h|⟨_,ht,_⟩
  · exact h.1
  let v := sign i * sign j
  have hv : v ≠ 0 := mul_ne_zero (sign_ne _) (sign_ne _)
  have hu : IsOpen {x : ℝ | 0 < v * x} := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  exfalso
  apply infinite_of_mem_nhds v (hu.mem_nhds (mul_self_pos.mpr hv))
  apply ht.subset
  intro x hx
  have he := (hl.new_center x).unique (hs s x).leading
  have ht := hq.step hf (hs s x) _ (holds b i j s x hx)
  have hy := normal_zero (hs s x).expansion ((hs s x).alone ha) ht
  rw [show M s x = M s c from he.symm] at hy
  simpa [child,divide] using hy

end Plane.Foliate.Circuit
