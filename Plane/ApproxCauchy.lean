import Plane.ApproxTube
import Plane.Cauchy

/-! # Turning uniform complex disks into effective bounds for all real derivatives -/
noncomputable section
namespace Plane.Approx
open Euler.Net Tame Filter Topology Metric
open scoped ContDiff

variable {D : ℕ → Set Pt} {t : ℕ → Pt → ℝ} {f : ℕ → Pt → ℝ}

theorem Tube.disk (h : Weight D t) (hf : Tube D t f) :
    ∃ k : ℕ, ∃ g : ℕ → Z → ℂ, (∀ e x, g e (embed x) = (f e x : ℂ)) ∧
      ∀ c ∈ domain D, ∀ w ∈ ball (insert c) ((scale t c ^ k)⁻¹),
        AnalyticAt ℂ (g c.1) w ∧ ‖g c.1 w - (f c.1 c.2.2 : ℂ)‖ ≤ 1/4 ∧
          ‖g c.1 w‖ ≤ scale t c ^ k := by
  obtain ⟨g,hg,l,hl⟩ := hf
  refine ⟨l+2,g,hg,?_⟩
  intro c hc w hw
  have hu := h.large c hc
  have hp : 0 < scale t c := by linarith
  have h1 : 1 ≤ scale t c := by linarith
  have hd : scale t c ^ l * ‖w - insert c‖ < 1/4 := by
    rw [mem_ball,dist_eq_norm,← one_div,lt_div_iff₀ (by positivity : 0 < scale t c ^ (l+2)),
      pow_add] at hw
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    calc
      _ ≤ scale t c ^ l * ‖w - insert c‖ * scale t c ^ 2 := by gcongr; nlinarith
      _ = ‖w - insert c‖ * (scale t c ^ l * scale t c ^ 2) := by ring
      _ < 1 := hw
  obtain ⟨hb,ha⟩ := hl c hc
  have hs := ball_subset_ball (inv_anti₀ (by positivity : 0 < scale t c ^ l)
    (pow_le_pow_right₀ h1 (by omega : l ≤ l+2))) hw
  obtain ⟨ha,hh⟩ := ha w (by rwa [mem_ball,dist_eq_norm] at hs)
  rw [show (f c.1 c.2.2 : ℂ) = g c.1 (insert c) from (hg _ _).symm]
  refine ⟨ha,hh.trans hd.le,?_⟩
  have he := norm_sub_norm_le (g c.1 w) (g c.1 (insert c))
  rw [pow_add]
  nlinarith [one_le_pow₀ (n := l) h1,show 4 ≤ scale t c ^ 2 by nlinarith]

theorem cauchy (h : Weight D t) (hs : ∀ e, ContDiff ℝ ∞ (f e))
    (hz : ∀ e p, p ∉ D e → ∀ n, iteratedFDeriv ℝ n (f e) p = 0)
    (k : ℕ) (b : Center → ℝ)
    (hg : ∀ c ∈ domain D, ∃ g : Z → ℂ,
      (∀ᶠ x in 𝓝 c.2.2, (f c.1 x : ℂ) = g (embed x)) ∧
      0 < b c ∧ ∀ w ∈ ball (insert c) ((scale t c ^ k)⁻¹),
        AnalyticAt ℂ g w ∧ ‖g w‖ ≤ b c)
    (hb : ∃ B : ℕ × ℕ × ℕ → ℕ, Primrec B ∧ ∀ c ∈ domain D, ∀ n : ℕ,
      (2 * Real.exp 1 / ((scale t c ^ k)⁻¹))^n * n.factorial * b c ≤ B (c.1,c.2.1,n)) :
    Bounds f := by
  obtain ⟨B,hB,hb⟩ := hb
  refine ⟨hs,B,hB,?_⟩
  intro e R n x hx
  by_cases hd : x ∈ D e
  · let c : Center := (e,R,x)
    have hc : c ∈ domain D := ⟨hd,hx⟩
    obtain ⟨g,he,hp,ha⟩ := hg c hc
    have hu : 0 < scale t c := by linarith [h.large c hc]
    have hm : Complex.ofRealLI ∘ f e =ᶠ[𝓝 x] g ∘ embed := he
    have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [← Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hs e).contDiffAt hn,
      (hm.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (Gevrey.real_bound (w := x) (f := g) embed_norm
      (by positivity : 0 < (scale t c ^ k)⁻¹) hp (fun w hw => (ha w hw).1)
      (fun w hw => (ha w hw).2) n).trans (hb c hc n)
  rw [hz e x hd n,norm_zero]
  positivity

end Plane.Approx
