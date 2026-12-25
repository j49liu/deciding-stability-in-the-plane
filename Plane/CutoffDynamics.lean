import Plane.CutoffContact

/-! # The dynamical conclusions of the smooth cutoff construction -/

noncomputable section
namespace Plane.Cutoff
open Plane.Return.Cutoff Filter Topology Set Real Index Rates

variable {U : ℕ → ℕ → Prop} {G : ℕ → ℝ → ℝ → ℝ} {e n : ℕ}
  {H : ℝ → ℝ → ℝ} {σ r : ℝ} {X : ℝ → ℂ} {z : ℂ}

theorem radial_order (h : ContDiff ℝ 1 (coeff H)) (hx : ODE.Solves (field σ H) z X) :
    (0 ≤ σ → MonotoneOn (fun t => ‖X t‖) (Ici 0)) ∧
    (σ ≤ 0 → AntitoneOn (fun t => ‖X t‖) (Ici 0)) := by
  have he (t : ℝ) (ht : 0 ≤ t) := ((realizes h σ).maximal _ _ hx t ht).2
  constructor
  · intro hs s hs' t ht hst
    dsimp only
    rw [← he s hs',← he t ht]
    exact (norm_monotone h z).1 hs hst
  · intro hs s hs' t ht hst
    dsimp only
    rw [← he s hs',← he t ht]
    exact (norm_monotone h z).2 hs hst

theorem first_return (h : ContDiff ℝ 1 (coeff H)) (hr : 0 < r)
    (hx : ODE.Solves (field σ H) r X) :
    X (2*π) = (P h σ r:ℂ) ∧ 0 < P h σ r ∧
      ∀ t ∈ Ioo 0 (2*π), ∀ y : ℝ, 0 < y → X t ≠ y := by
  have he (t : ℝ) (ht : 0 ≤ t) : X t = spin ‖X t‖ t := by
    rw [← ((realizes h σ).maximal _ _ hx t ht).2]
    exact from_axis h σ hr.le _
  refine ⟨?_,(germ h σ (a := r+1) (by positivity)).positive _ ⟨hr,lt_add_one _⟩,?_⟩
  · rw [he _ two_pi_pos.le,spin_return,← ((realizes h σ).maximal _ _ hx _ two_pi_pos.le).2]
    rfl
  intro t ht y hy hy'
  have hc := congrArg Complex.re (he t ht.1.le)
  rw [hy',Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg hy.le] at hc
  have hh : y = y * cos t := by simpa [spin,Complex.exp_ofReal_mul_I_re] using hc
  have ht' : cos t = 1 := mul_left_cancel₀ hy.ne' (hh.symm.trans (mul_one _).symm)
  exact ht.1.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos,ht.1]) ht.2).mp ht')

theorem periodic_solution (hs : BandScore U G) (h : ContDiff ℝ 1 (coeff (G e)))
    (hσ : σ ≠ 0) (hz : z ≠ 0) (hx : ODE.Solves (field σ (G e)) z X)
    (hp : ∃ t : ℝ, 0 < t ∧ X t = z) :
    (∀ t, 0 ≤ t → X t = Complex.exp (t*Complex.I)*z) ∧
    P h σ ‖z‖ = ‖z‖ ∧ ∃ c : ℝ, c ≠ 0 ∧
    Tendsto (fun x => (P h σ x-x)/(x-‖z‖)^2) (𝓝[≠] ‖z‖) (𝓝 c) := by
  obtain ⟨n,hm,he⟩ := (periodic_iff hs h hσ hz).mp ⟨_,hx,hp⟩
  obtain ⟨hf,hc,ht⟩ := double_displacement hs h hσ hm he
  have ho : ODE.Solves (field σ (G e)) z (fun t : ℝ => Complex.exp (t*Complex.I)*z) :=
    ⟨by simp,fun t _ => (rotates hs hm he σ t).hasDerivWithinAt⟩
  exact ⟨fun _ ht => hx.unique ho (regular σ h).locallyLipschitz ht,hf,_,hc,ht⟩

theorem dynamics (hs : BandScore Shifted G) (hc : ∀ e, ContDiff ℝ 1 (coeff (G e))) :
    Complete PiThree (fun e => ODE.LS (field 1 (G e))) ∧
    Complete SigmaThree (fun e => ODE.LAS (field (-1) (G e))) ∧
    (∀ e, ¬ ODE.LAS (field 1 (G e)) ∧ ODE.LS (field (-1) (G e))) ∧
    (∀ e σ z, (field σ (G e) z = 0 ↔ z = 0) ∧
      ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field σ (G e))) ∧
    (∀ e σ, σ ≠ 0 → ∀ z, z ≠ 0 →
      ((∃ X, ODE.Solves (field σ (G e)) z X ∧ ∃ t : ℝ, 0 < t ∧ X t = z) ↔
        ∃ n, ¬ Rates.Universal.U e n ∧ radius n = ‖z‖)) := by
  refine ⟨plus hs hc,minus hs hc,fun e =>
    ⟨((signed hs (hc e)).1 one_pos).2,((signed hs (hc e)).2 neg_one_lt_zero).1⟩,
    fun e σ z => ⟨sole _ _ _,?_⟩,fun e σ hσ z hz => ?_⟩
  · obtain ⟨X,hX,hd,_⟩ := complete (hc e) σ z
    exact ⟨X,hX,hd⟩
  · simpa only [Shifted,Nat.add_sub_cancel] using periodic_iff hs (hc e) hσ hz

end Plane.Cutoff
