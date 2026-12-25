import Plane.CutoffDefs
import Plane.Complete
import Plane.OscMaximal
import Plane.FlowPeriodic

/-!
# Global solutions for the Cartesian cutoff

The auxiliary system for angle and log-amplitude has bounded speed.
Solving it on the full real line gives both directions of time and
an explicit formula for the direction of every nonzero trajectory.
-/

noncomputable section
namespace Plane.Cutoff
open Plane.Return.Cutoff Plane.Evolution Filter Topology Set Real

variable {H : ℝ → ℝ → ℝ} {σ : ℝ}

theorem d_le (t : ℝ) : d t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)

theorem coeff_bounds (H : ℝ → ℝ → ℝ) (z : ℂ) :
    0 ≤ coeff H z ∧ coeff H z ≤ 2 := by
  have hχ (a : ℝ) : 0 ≤ χ a ∧ χ a ≤ 1 := by
    unfold χ
    split
    · exact ⟨(d_pos _).le,d_le _⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have hQ : 0 ≤ Q H z ∧ Q H z ≤ 1 := by
    unfold Q
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨mul_nonneg (d_pos _).le (hχ _).1,
        (mul_le_of_le_one_left (hχ _).1 (d_le _)).trans (hχ _).2⟩
  unfold coeff
  split
  · exact ⟨le_rfl,zero_le_two⟩
  · exact ⟨mul_nonneg (d_pos _).le (add_nonneg (sq_nonneg _) hQ.1),
      (mul_le_of_le_one_left (add_nonneg (sq_nonneg _) hQ.1) (d_le _)).trans
        (by linarith [sin_sq_le_one (1/‖z‖^2),hQ.2])⟩

theorem sole (σ : ℝ) (H : ℝ → ℝ → ℝ) (z : ℂ) : field σ H z = 0 ↔ z = 0 := by
  have hn : ((σ * coeff H z : ℝ) : ℂ)+Complex.I ≠ 0 := fun h => by
    simpa using congrArg Complex.im h
  simp only [field,mul_eq_zero,hn,false_or]

theorem regular (σ : ℝ) {n : WithTop ℕ∞} (h : ContDiff ℝ n (coeff H)) :
    ContDiff ℝ n (field σ H) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h)).add contDiff_const).mul contDiff_id

def spin (r t : ℝ) := (r : ℂ)*Complex.exp (t*Complex.I)

theorem spin_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖spin r t‖ = r := by
  simp [spin,Complex.norm_exp_ofReal_mul_I,abs_of_nonneg hr]

def lifted (σ : ℝ) (H : ℝ → ℝ → ℝ) (z : ℂ) (p : ℝ × ℝ) :=
  ((1:ℝ),σ*coeff H (spin (exp p.2) p.1 * z))

theorem lifted_global (h : ContDiff ℝ 1 (coeff H)) (σ : ℝ) (z : ℂ) :
    ∃ u, u 0 = 0 ∧ ∀ t, HasDerivAt u (σ*coeff H (spin (exp (u t)) t * z)) t := by
  have hcast : ContDiff ℝ 1 Complex.ofReal := Complex.ofRealCLM.contDiff
  have hs : ContDiff ℝ 1 (lifted σ H z) := by unfold lifted spin; fun_prop
  let C := 1+|σ| * 2
  have hc : 0 ≤ C := by unfold C; positivity
  have hb (p : ℝ × ℝ) : ‖lifted σ H z p‖ ≤ C := by
    rw [lifted,Prod.norm_def,norm_one,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (coeff_bounds _ _).1]
    exact max_le (le_add_of_nonneg_right (by positivity))
      ((mul_le_mul_of_nonneg_left (coeff_bounds _ _).2 (abs_nonneg _)).trans
        (le_add_of_nonneg_left zero_le_one))
  obtain ⟨γ,hγ,hd⟩ := Radial.bounded_global _ (L := ⟨C,hc⟩) hs.locallyLipschitz hb 0
  have ht (t : ℝ) : HasDerivAt (fun s => (γ s).1-s) 0 t := by
    have hd' : HasDerivAt (fun s => (γ s).1) 1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
    simpa using hd'.fun_sub (hasDerivAt_id' t)
  have he (t : ℝ) : (γ t).1 = t := by
    have hh := is_const_of_deriv_eq_zero (fun t => (ht t).differentiableAt)
      (fun t => (ht t).deriv) t 0
    simpa [hγ,sub_eq_zero] using hh
  refine ⟨fun t => (γ t).2,by simp [hγ],fun t => ?_⟩
  have hu : HasDerivAt (fun t => (γ t).2) (lifted σ H z (γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
  simpa [lifted,he] using hu

theorem spin_deriv {r : ℝ → ℝ} {a t : ℝ} (h : HasDerivAt r (a*r t) t) :
    HasDerivAt (fun s => spin (r s) s) (((a:ℂ)+Complex.I)*spin (r t) t) t := by
  have hd := (((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).cexp
  convert! h.ofReal_comp.fun_mul hd using 1
  simp only [spin,Complex.ofReal_mul,Complex.ofReal_one]
  ring

theorem complete (h : ContDiff ℝ 1 (coeff H)) (σ : ℝ) (z : ℂ) :
    ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field σ H) ∧
      ∃ u, (∀ t, X t = spin (exp (u t)) t * z) ∧
        ∀ t, HasDerivAt u (σ*coeff H (X t)) t := by
  obtain ⟨u,hu,hd⟩ := lifted_global h σ z
  refine ⟨fun t => spin (exp (u t)) t * z,by simp [spin,hu],fun t => ?_,u,fun _ => rfl,hd⟩
  have he := (hd t).exp
  rw [mul_comm] at he
  convert! (spin_deriv he).mul_const z using 1
  simp only [field,mul_assoc]


variable (h : ContDiff ℝ 1 (coeff H))

def flow (σ : ℝ) := LocalFlow.evolution (regular σ h) ((sole _ _ _).mpr rfl)

theorem realizes (σ : ℝ) : ODE.Realizes (flow h σ) (field σ H) :=
  LocalFlow.realizes (regular σ h) _

theorem live (σ : ℝ) (z : ℂ) (t : ℝ) : (flow h σ).live z t := by
  obtain ⟨X,hX,hd,_⟩ := complete h σ z
  exact ⟨X,hX,fun s _ => hd s⟩

theorem formula (σ : ℝ) (z : ℂ) :
    ∃ u : ℝ → ℝ, (∀ t, (flow h σ).run z t = spin (exp (u t)) t * z) ∧
      (∀ t, ‖(flow h σ).run z t‖ = exp (u t)*‖z‖) ∧
      ∀ t, HasDerivAt u (σ*coeff H ((flow h σ).run z t)) t := by
  obtain ⟨X,hX,hd,u,he,hu⟩ := complete h σ z
  have hm (t : ℝ) : (flow h σ).run z t = X t :=
    (show LocalFlow.Arc (field σ H) z t X from ⟨hX,fun s _ => hd s⟩).value
      (regular σ h).locallyLipschitz
  refine ⟨u,fun t => (hm t).trans (he t),fun t => ?_,fun t => ?_⟩
  · rw [hm,he,norm_mul,spin_norm (exp_pos _).le]
  · rw [hm]; exact hu t

theorem norm_pos (σ : ℝ) {z : ℂ} (hz : 0 < ‖z‖) (t : ℝ) : 0 < ‖(flow h σ).run z t‖ := by
  obtain ⟨u,_,he,_⟩ := formula h σ z
  rw [he]
  exact mul_pos (exp_pos _) hz

theorem norm_rate (σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s => ‖(flow h σ).run z s‖)
      (σ * (‖(flow h σ).run z t‖ * coeff H ((flow h σ).run z t))) t := by
  obtain ⟨u,_,he,hu⟩ := formula h σ z
  convert! (hu t).exp.mul_const ‖z‖ using 1
  · exact funext he
  · rw [he]; ring

theorem norm_monotone (z : ℂ) :
    (0 ≤ σ → Monotone (fun t => ‖(flow h σ).run z t‖)) ∧
    (σ ≤ 0 → Antitone (fun t => ‖(flow h σ).run z t‖)) := by
  have hd : Differentiable ℝ (fun t => ‖(flow h σ).run z t‖) :=
    fun t => (norm_rate h σ z t).differentiableAt
  constructor
  · intro hσ
    apply monotone_of_deriv_nonneg hd
    intro t
    rw [(norm_rate h σ z t).deriv]
    exact mul_nonneg hσ (mul_nonneg (norm_nonneg _) (coeff_bounds _ _).1)
  · intro hσ
    apply antitone_of_deriv_nonpos hd
    intro t
    rw [(norm_rate h σ z t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg hσ (mul_nonneg (norm_nonneg _) (coeff_bounds _ _).1)

theorem injective (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (fun z => (flow h σ).run z t) := by
  intro x y he
  let b := LocalFlow.evolution (F := -field σ H) (regular σ h).neg (by simp [field])
  have hr : Reverses (flow h σ) b := LocalFlow.reverses (regular σ h) _
  exact (hr.forward x t ht (live h σ _ _)).2.symm.trans
    ((congrArg (fun z => b.run z t) he).trans (hr.forward y t ht (live h σ _ _)).2)

theorem from_axis (σ : ℝ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (flow h σ).run r t = spin ‖(flow h σ).run r t‖ t := by
  obtain ⟨u,he,hn,_⟩ := formula h σ r
  rw [hn,he,Complex.norm_real,Real.norm_of_nonneg hr,spin,spin,Complex.ofReal_mul]
  ring

theorem hit_axis (σ : ℝ) (z : ℂ) :
    ∃ t ∈ Icc 0 (2*π), (flow h σ).run z t = ((‖(flow h σ).run z t‖:ℝ):ℂ) := by
  obtain ⟨u,he,hn,_⟩ := formula h σ z
  obtain ⟨t,ht,heq⟩ : ∃ t ∈ Icc 0 (2*π), t+z.arg = 0 ∨ t+z.arg = 2*π := by
    rcases le_total z.arg 0 with ha|ha
    · exact ⟨-z.arg,⟨by linarith,by linarith [Complex.neg_pi_lt_arg z,pi_pos]⟩,
        .inl (by ring)⟩
    · exact ⟨2*π-z.arg,⟨by linarith [Complex.arg_le_pi z,pi_pos],by linarith⟩,.inr (by ring)⟩
  have hex : Complex.exp (t*Complex.I) * Complex.exp (z.arg*Complex.I) = 1 := by
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    rcases heq with heq|heq <;> simp [heq,Complex.exp_two_pi_mul_I]
  refine ⟨t,ht,?_⟩
  rw [hn,he,spin,Complex.ofReal_mul]
  calc
    _ = ((exp (u t):ℂ)*Complex.exp (t*Complex.I)) *
          ((‖z‖:ℂ)*Complex.exp (z.arg*Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by rw [mul_mul_mul_comm,hex,mul_one]

end Plane.Cutoff
