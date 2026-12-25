import Plane.CutoffFlow
import Plane.ReturnCompleteness

/-! # One full turn of the cutoff field and its transverse section -/

noncomputable section
namespace Plane.Cutoff
open Plane.Return.Cutoff Evolution Filter Topology Set Real

theorem spin_coeff (H : ℝ → ℝ → ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    coeff H (spin r t) = b H t r := by
  have hn : spin r t ≠ 0 := norm_pos_iff.mp ((spin_norm hr.le t).symm ▸ hr)
  have hi : (spin r t).im = r*sin t := by simp [spin,Complex.exp_ofReal_mul_I_im]
  have he : (spin r t).re = r*cos t := by simp [spin,Complex.exp_ofReal_mul_I_re]
  rw [coeff,ite_eq_right hn,spin_norm hr.le,Q,hi,he,spin_norm hr.le,
    mul_div_mul_left _ _ hr.ne']
  simp only [b,q,mul_eq_zero,hr.ne',false_or]

theorem spin_return (r : ℝ) : spin r (2*π) = r := by
  simp [spin,Complex.exp_two_pi_mul_I]

variable {H : ℝ → ℝ → ℝ} {σ : ℝ} (h : ContDiff ℝ 1 (coeff H)) {r : ℝ}

theorem agree {T : ℝ} (ht : 0 < T) {γ : ℝ → ℂ} {z : ℂ} (h₀ : γ 0 = z)
    (hc : ContinuousOn γ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt γ (field σ H (γ t)) t) :
    EqOn γ ((flow h σ).run z) (Icc 0 T) := by
  have he : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (field σ H (γ t)) (Ici t) t := by
    intro t ht'
    rcases ht'.1.eq_or_lt with hte|htp
    · subst t
      have hs : Ioo 0 T ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT ht
      have hg : ContinuousWithinAt γ (Ioo 0 T) 0 :=
        (hc.continuousWithinAt (left_mem_Icc.mpr ht.le)).mono Ioo_subset_Icc_self
      refine hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) hg hs ?_
      have hf := (regular σ h).continuous.continuousAt.tendsto.comp
        (hg.tendsto.mono_left (nhdsWithin_le_of_mem hs))
      exact hf.congr' ((eventually_mem_set.mpr hs).mono fun t ht => (hd _ ht).deriv.symm)
    · exact (hd _ ⟨htp,ht'.2⟩).hasDerivWithinAt
  have hl := live h σ z T
  have hf := continuous_run hl
  let S := γ '' Icc 0 T ∪ (flow h σ).run z '' Icc 0 T
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn hf)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    (regular σ h).locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field σ H)
    (s := fun _ => S) (fun _ _ => hL) hc he
    (fun t ht => .inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) hf
    (fun t _ => (LocalFlow.solves (regular σ h) (live h σ z t)).hasDerivWithinAt)
    (fun t ht => .inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) (h₀.trans ((flow h σ).start _).symm)

def P (σ : ℝ) (r : ℝ) := ‖(flow h σ).run r (2*π)‖

theorem arc (σ : ℝ) (hr : 0 < r) :
    Arc σ (b H) r (fun t => ‖(flow h σ).run r t‖) := by
  have hp : 0 < ‖(r:ℂ)‖ := by simpa using hr.ne'
  refine ⟨by simp [(flow h σ).start,abs_of_pos hr],(continuous_run (live h σ _ _)).norm,
    fun t _ => ⟨norm_pos h σ hp t,?_⟩⟩
  have he := spin_coeff H (norm_pos h σ hp t) t
  rw [← from_axis h σ hr.le] at he
  rw [← he]
  exact norm_rate h σ _ t

theorem arc_lift {u : ℝ → ℝ} (hu : Arc σ (b H) r u) :
    EqOn (fun t => spin (u t) t) ((flow h σ).run r) (Icc 0 (2*π)) := by
  refine agree h two_pi_pos (by simp [spin,hu.1]) ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => Complex.exp (t*Complex.I)) (Icc 0 (2*π)) := by fun_prop
    exact (Complex.continuous_ofReal.comp_continuousOn hu.2.1).mul hc
  · intro t ht
    obtain ⟨hp,hd⟩ := hu.2.2 t ht
    rw [field,spin_coeff _ hp]
    exact spin_deriv (by convert! hd using 1; ring)

theorem full_turn (σ : ℝ) {a : ℝ} : Turn σ (b H) a (P h σ) := by
  refine ⟨fun r hr => ⟨_,arc h σ hr.1⟩,fun r hr u hu => ?_⟩
  have he := arc_lift h hu (right_mem_Icc.mpr two_pi_pos.le)
  rw [from_axis h σ hr.1.le] at he
  simp only [spin_return,Complex.ofReal_inj] at he
  exact he


theorem P_continuous (σ : ℝ) : Continuous (P h σ) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  exact ((continuous_at_time (live h σ (r : ℂ) (2*π))).comp
    Complex.continuous_ofReal.continuousAt).norm

theorem ordered (σ : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) {t : ℝ} (ht : 0 ≤ t) :
    ‖(flow h σ).run x t‖ < ‖(flow h σ).run y t‖ := by
  by_contra! hbad
  let D (s : ℝ) := ‖(flow h σ).run x s‖ - ‖(flow h σ).run y s‖
  have hd : ContinuousOn D (Icc 0 t) := (continuous_run (live h σ _ _)).norm.sub
    (continuous_run (live h σ _ _)).norm
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hd (show 0 ∈ _ from
    ⟨by simpa [D,(flow h σ).start,abs_of_nonneg hx,abs_of_pos (hx.trans_lt hy)] using hy.le,
      sub_nonneg.mpr hbad⟩)
  have hu : (x:ℂ) = (y:ℂ) := by
    apply injective h σ hs.1
    change (flow h σ).run x s = (flow h σ).run y s
    rw [from_axis h σ hx,from_axis h σ (hx.trans hy.le),sub_eq_zero.mp he]
  exact hy.ne (Complex.ofReal_injective hu)

theorem germ (σ : ℝ) {a : ℝ} (ha : 0 < a) : Return.Germ (P h σ) a where
  radius := ha
  positive r hr := norm_pos h σ (by simpa using hr.1.ne') _
  order := fun _ hx _ _ hxy => ordered h σ hx.1.le hxy two_pi_pos.le
  cont := (P_continuous h σ).continuousOn

def sectionData (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    Return.Section (flow h σ) (P h σ) a where
  germ := germ h σ ha
  ray := Complex.ofReal
  norm_ray _ hr := by simp [abs_of_pos hr]
  time := fun _ => 2*π
  lower := ⟨_,two_pi_pos,fun _ _ => le_rfl⟩
  hit r hr := ⟨live h σ _ _,by rw [from_axis h σ hr.1.le,spin_return]; rfl⟩
  arcs ε he := by
    obtain ⟨δ,hd,hδ⟩ := (flow h σ).small_for_finite_time (2*π) he
    exact ⟨δ,hd,fun r hr => hδ (r:ℂ) (by simpa [abs_of_pos hr.1] using hr.2)⟩
  first ε he := by
    obtain ⟨δ,hd,hδ⟩ := (flow h σ).small_for_finite_time (2*π) he
    refine ⟨δ,hd,fun z hz hz' => ?_⟩
    obtain ⟨t,ht,hu⟩ := hit_axis h σ z
    exact ⟨t,ht.1,fun s hs => hδ z hz' s ⟨hs.1,hs.2.trans ht.2⟩,
      _,⟨norm_pos h σ hz t,(hδ z hz' t ht).2⟩,hu⟩

variable {U : ℕ → ℕ → Prop} {G : ℕ → ℝ → ℝ → ℝ} {e : ℕ}

theorem signed (hs : BandScore U G) (hc : ContDiff ℝ 1 (coeff (G e))) :
    (0 < σ → (ODE.LS (field σ (G e)) ↔ Set.Infinite {n | ¬ U e (n+1)}) ∧
      ¬ ODE.LAS (field σ (G e))) ∧
    (σ < 0 → ODE.LS (field σ (G e)) ∧
      (ODE.LAS (field σ (G e)) ↔ Set.Finite {n | ¬ U e (n+1)})) := by
  have h₁ := realizes hc σ
  have h₂ := sectionData hc σ one_pos
  rw [← h₁.ls,← h₁.las,h₂.ls_iff,h₂.las_iff]
  exact classification hs h₂.germ (full_turn hc σ)

open Rates Index

theorem plus (hs : BandScore Shifted G) (hc : ∀ e, ContDiff ℝ 1 (coeff (G e))) :
    Complete PiThree (fun e => ODE.LS (field 1 (G e))) := by
  have he : (fun e => ODE.LS (field 1 (G e))) = (fun e => ¬ Index.Cofinite e) := by
    funext e
    apply propext
    rw [((signed hs (hc e)).1 one_pos).1]
    simp only [Shifted,Nat.add_sub_cancel]
    rfl
  exact he.symm ▸ coinfinite_complete

theorem minus (hs : BandScore Shifted G) (hc : ∀ e, ContDiff ℝ 1 (coeff (G e))) :
    Complete SigmaThree (fun e => ODE.LAS (field (-1) (G e))) := by
  have he : (fun e => ODE.LAS (field (-1) (G e))) = Index.Cofinite := by
    funext e
    apply propext
    rw [((signed hs (hc e)).2 neg_one_lt_zero).2]
    simp only [Shifted,Nat.add_sub_cancel]
    rfl
  exact he.symm ▸ cofinite_complete

end Plane.Cutoff
