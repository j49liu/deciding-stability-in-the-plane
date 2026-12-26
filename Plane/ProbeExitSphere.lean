import Plane.ProbeCoords
import Plane.CycleStability

/-!
# A compact direction parameter for exit certificates

The maximum-norm unit square contains the Euclidean unit circle. Off
the circle we use a strict inequality, so the test at every point is open.
-/

noncomputable section
namespace Plane.Probe.Exit
open Euler.Net Scalar.Numeric Set Metric Filter Topology
open Escape (coords)

abbrev Ratio := ℕ × ℕ

def number (q : Ratio) := (q.1:ℝ)/q.2

theorem nonneg (q : Ratio) : 0 ≤ number q := by unfold number; positivity

private theorem code (q : ℚ) (hq : (0:ℝ) ≤ q) : ∃ u, number u = q := by
  have h : 0 ≤ q := by exact_mod_cast hq
  have h' : (q.num.toNat:ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  exact ⟨(q.num.toNat,q.den),by simp only [number,h',Rat.cast_def]⟩

def Reach (f : Evolution ℂ) (r : ℝ) (u : Pt) (t : Ratio) :=
  0 < number t ∧ f.live (r • coords.symm u) (number t) ∧
  (2*r)^2 < ‖f.run (r • coords.symm u) (number t)‖^2

def Check (f : Evolution ℂ) (r : ℝ) (n : ℕ) (u : Pt) :=
  0 < r ∧ r < 1/((n:ℝ)+1) ∧ (‖coords.symm u‖^2 ≠ 1 ∨ ∃ t, Reach f r u t)

variable {f : Evolution ℂ} {r : ℝ} {x : ℂ}

private theorem rational_time {s : ℝ} (hs : 0 ≤ s) (hl : f.live x s)
    (he : r < ‖f.run x s‖) :
    ∃ t, 0 < number t ∧ f.live x (number t) ∧ r < ‖f.run x (number t)‖ := by
  let W := {p : ℂ × ℝ | f.live p.1 p.2 ∧ r < ‖f.run p.1 p.2‖}
  have ho : IsOpen W :=
    f.continuous.isOpen_inter_preimage f.domain (isOpen_lt continuous_const continuous_norm)
  have hp : IsOpen {t | (x,t) ∈ W} := ho.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (hp.mem_nhds (x := s) ⟨hl,he⟩)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show s < s+d by linarith)
  have hq₀ := hs.trans_lt hq
  obtain ⟨t,ht⟩ := code q hq₀.le
  refine ⟨t,?_⟩
  rw [ht]
  exact ⟨hq₀,h (by rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]; linarith)⟩

theorem all_iff (f : Evolution ℂ) (r : ℝ) (n : ℕ) :
    (∀ u, ‖u‖ ≤ 1 → Check f r n u) ↔
      0 < r ∧ r < 1/((n:ℝ)+1) ∧ f.Exits r (2*r) := by
  constructor
  · intro h
    obtain ⟨hr,hb,_⟩ := h 0 (by simp)
    refine ⟨hr,hb,fun x hx => ?_⟩
    let z := r⁻¹ • x
    have hz : ‖z‖ = 1 := by
      rw [show z = r⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (by positivity),hx,
        inv_mul_cancel₀ hr.ne']
    have hu := (h (coords z) ((norm_coords z).trans hz.le)).2.2
    have hne : ‖coords.symm (coords z)‖^2 = 1 := by simp [hz]
    obtain ⟨t,ht,hl,he⟩ := hu.resolve_left (not_not.mpr hne)
    have heq : r • coords.symm (coords z) = x := by
      rw [coords.symm_apply_apply,show z = r⁻¹ • x from rfl,smul_inv_smul₀ hr.ne']
    rw [heq] at hl he
    exact ⟨_,ht.le,hl,lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) he⟩
  · rintro ⟨hr,hb,h⟩ u _
    refine ⟨hr,hb,or_iff_not_imp_left.mpr ?_⟩
    intro hne
    have hu : ‖coords.symm u‖ = 1 := by nlinarith [not_not.mp hne,norm_nonneg (coords.symm u)]
    have hx : ‖r • coords.symm u‖ = r := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,hu,mul_one]
    obtain ⟨s,hs,hl,he⟩ := h _ hx
    obtain ⟨t,ht,hl',he'⟩ := rational_time hs hl he
    exact ⟨t,ht,hl',pow_lt_pow_left₀ he' (by positivity) (by decide)⟩

theorem exit_iff (f : Evolution ℂ) (n : ℕ) :
    (∃ q, ∀ u, ‖u‖ ≤ 1 → Check f (number q) n u) ↔ Cycle.ExitTest f n := by
  simp only [all_iff,Cycle.ExitTest]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨(q.1:ℚ)/q.2,?_⟩
    simpa only [Rat.cast_div,Rat.cast_natCast,number] using hq
  · rintro ⟨q,hq,hb,h⟩
    obtain ⟨a,ha⟩ := code q hq.le
    exact ⟨a,by rw [ha]; exact ⟨hq,hb,h⟩⟩

end Plane.Probe.Exit
