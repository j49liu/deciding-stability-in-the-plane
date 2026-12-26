import Plane.FoliateLiftTerminal

/-! # The single-branch sign test in the original chart -/
noncomputable section
namespace Plane.Foliate
open Euler.Net Resolve Filter Topology Departure
open BlowupJet (sign sign_ne)
open Escape (coords)

def GraphSign (F : Pt → Pt) (s t : ℝ) :=
  ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
    (∀ᶠ x in 𝓝 (0:ℝ), F ![s*x,ψ x] 1 = 0) ∧
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < t * F ![s*x,ψ x] 0

variable {A : Jet} {F : Pt → Pt} {r t : ℝ} {i j : Bool}

theorem graph_sign_iff : GraphSign F (sign i) t ↔
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0:ℝ), F ![x,ψ x] 1 = 0) ∧
      ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < t * F ![sign i*x,ψ (sign i*x)] 0 := by
  have ha : AnalyticAt ℝ (fun x : ℝ => sign i*x) 0 := analyticAt_const.mul analyticAt_id
  have ht : Tendsto (fun x : ℝ => sign i*x) (𝓝 0) (𝓝 0) := by
    simpa using ha.continuousAt.tendsto
  constructor
  · rintro ⟨ψ,hψ,h0,hg,hp⟩
    refine ⟨fun x => ψ (sign i*x),hψ.comp_of_eq ha (mul_zero _),by simp [h0],?_,?_⟩
    · simpa using ht.eventually hg
    simpa using hp
  rintro ⟨ψ,hψ,h0,hg,hp⟩
  exact ⟨fun x => ψ (sign i*x),hψ.comp_of_eq ha (mul_zero _),by simp [h0],ht.eventually hg,hp⟩

private theorem graph_coord (i j : Bool) (ψ : ℝ → ℝ) (x : ℝ) :
    coords (mirror i j (graph ψ x)) = ![sign i*x,sign j*ψ x] := by
  funext k
  fin_cases k <;> rfl

theorem single_graph (hr : r ≠ 0) :
    (∃ ψ, Nullcline (fun w => (backward F r i j w).im) ψ ∧
      ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < (backward F r i j (graph ψ x)).re) ↔
    GraphSign F (sign i) (-sign i * r) := by
  have he (ψ : ℝ → ℝ) (x : ℝ) : (backward F r i j (graph ψ x)).im = 0 ↔
      F ![sign i*x,sign j*ψ x] 1 = 0 := by
    rw [backward_im_apply,graph_coord]
    simp [sign_ne,hr]
  have hh (ψ : ℝ → ℝ) (x : ℝ) : (backward F r i j (graph ψ x)).re =
      -sign i * r * F ![sign i*x,sign j*ψ x] 0 := by
    rw [backward_re_apply,graph_coord]
    ring
  constructor
  · rintro ⟨ψ,⟨hψ,h0,hg⟩,hp⟩
    refine ⟨fun x => sign j * ψ x,analyticAt_const.mul hψ,by simp [h0],?_,?_⟩
    · exact hg.mono fun x hx => (he ψ x).mp hx
    simpa only [hh] using hp
  rintro ⟨ψ,hψ,h0,hg,hp⟩
  refine ⟨fun x => sign j * ψ x,⟨analyticAt_const.mul hψ,by simp [h0],?_⟩,?_⟩
  · filter_upwards [hg] with x hx
    apply (he _ x).mpr
    simpa
  filter_upwards [hp] with x hx
  rw [hh]
  simpa using hx

theorem single_test_iff (hr : r ≠ 0) :
    SingleTest A F r i j ↔
      0 < -r * A (1,0) 0 ∨ A (1,0) 0 = 0 ∧ GraphSign F (sign i) (-sign i * r) := by
  rw [SingleTest,single_graph hr]

end Plane.Foliate
