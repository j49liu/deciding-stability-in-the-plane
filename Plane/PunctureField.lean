import Plane.Puncture

/-! # Exact local complexity for the inverse-square interpolation fields -/
noncomputable section
namespace Plane.Puncture
open Plane.Radial Plane.ODE Interpolation Rates Index Scalar
open scoped ContDiff
variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ)

theorem sign (s : ℝ) : 0 ≤ flat w e s := by
  unfold flat
  split
  · exact positive _ _ _
  · exact le_rfl

theorem missing {s : ℝ} (hs : 0 < s) : flat w e s = 0 ↔
    ∃ n : ℕ, s⁻¹ = 2*(n:ℝ)+1 ∧ ¬R e n := by
  rw [flat_pos w e hs]
  exact zeros w e (by positivity)

theorem near_zero :
    (∃ r : ℝ, 0 < r ∧ ∀ s, 0 < s → s < r → 0 < flat w e s) ↔
    Set.Finite {n | ¬R e n} := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨N,hN⟩ := exists_nat_gt r⁻¹
    apply (Set.finite_Iic N).subset
    intro n hn
    by_contra hb
    have hn' : (N:ℝ) < n := by
      exact_mod_cast (show N < n from not_le.mp hb)
    let s := 2*(n:ℝ)+1
    have hs : 0 < s := by unfold s; positivity
    have hi : r⁻¹ < s := by unfold s; linarith [show 0 ≤ (n:ℝ) by positivity]
    have hb' : s⁻¹ < r := by simpa using (one_div_lt_one_div_of_lt (inv_pos.mpr hr) hi)
    apply (h _ (inv_pos.mpr hs) hb').ne'
    exact (missing w e (inv_pos.mpr hs)).mpr ⟨n,by rw [inv_inv],hn⟩
  · intro h
    obtain ⟨N,hN⟩ := h.bddAbove
    let r := (2*(N:ℝ)+2)⁻¹
    have hr : 0 < r := by unfold r; positivity
    refine ⟨r,hr,fun s hs hb => lt_of_le_of_ne (sign w e s) ?_⟩
    intro hh
    obtain ⟨n,hn,hm⟩ := (missing w e hs).mp hh.symm
    have hmn : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N from hN hm)
    have hi : 2*(N:ℝ)+2 < s⁻¹ :=
      (lt_inv_comm₀ (by positivity) hs).mpr hb
    nlinarith [show 0 ≤ (N:ℝ) by positivity]

theorem stable_iff :
    Plane.ODE.LS (field (flat w e)) ↔ ¬ Set.Finite {n | ¬ R e n} := by
  rw [stable (c1 w e),← near_zero w e]
  simp only [not_exists,not_and,not_forall,not_lt,exists_prop]

theorem attraction_iff :
    Plane.ODE.LAS (field (-flat w e)) ↔ Set.Finite {n | ¬ R e n} := by
  rw [local_attract (A := -flat w e) (c1 w e).neg,← near_zero w e]
  simp only [Pi.neg_apply,neg_neg_iff_pos]

theorem ls_complete (v : Schedule Universal.U) :
    Complete PiThree (fun i => Plane.ODE.LS (field (flat v i))) := by
  simp only [stable_iff]
  exact coinfinite_complete

theorem las_complete (v : Schedule Universal.U) :
    Complete SigmaThree (fun i => Plane.ODE.LAS (field (-flat v i))) := by
  simp only [attraction_iff]
  exact cofinite_complete

theorem smooth_family :
    ∃ v : Schedule Universal.U, TaylorData (fun _ : Unit => fixed v) ∧
      (∀ e, ContDiff ℝ ∞ (field (flat v e)) ∧ ContDiff ℝ ∞ (field (-flat v e))) ∧
      Complete PiThree (fun i => Plane.ODE.LS (field (flat v i))) ∧
      Complete SigmaThree (fun i => Plane.ODE.LAS (field (-flat v i))) := by
  obtain ⟨v⟩ := schedule Universal.enumerable
  exact ⟨v,fixed_program v,fun i => ⟨regular (extension_smooth v i).1,
    regular (A := -flat v i) (extension_smooth v i).1.neg⟩,ls_complete v,las_complete v⟩


theorem complete (z : ℂ) :
    (∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field (flat w e))) ∧
    (∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field (-flat w e))) := by
  obtain ⟨M,hM,h⟩ := bounded_real w e
  have hb (s : ℝ) (hs : 0 ≤ s) : ‖flat w e s‖ ≤ M := by
    rcases hs.eq_or_lt with hs|hs
    · rw [flat_nonpos w e hs.ge,norm_zero]; linarith
    · rw [flat_pos w e hs]; exact h _ (inv_pos.mpr hs).le
  exact ⟨Radial.global (c1 w e) hb z, Radial.global (A := -flat w e) (c1 w e).neg
    (M := M) (fun s hs => by simpa using hb s hs) z⟩

theorem analytic_away {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℝ (field (flat w e)) z ∧ AnalyticAt ℝ (field (-flat w e)) z := by
  have hn : ContDiff ℝ ⊤ (fun z : ℂ => ‖z‖^2) := contDiff_norm_sq ℝ
  have h := (regular_away w e (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).comp z hn.contDiffAt
  have hc : ContDiffAt ℝ ⊤ (fun _ : ℂ => Complex.I) z := contDiffAt_const
  exact ⟨(((Complex.ofRealCLM.contDiff.contDiffAt.comp z h).add hc).mul contDiffAt_id).analyticAt,
    (((Complex.ofRealCLM.contDiff.contDiffAt.comp z h.neg).add hc).mul contDiffAt_id).analyticAt⟩

theorem radial_flat (n : ℕ) :
    iteratedFDeriv ℝ n (fun z : ℂ => flat w e (‖z‖^2)) 0 = 0 := by
  let f (z : ℂ) := ‖z‖^2
  have hn : ContDiff ℝ ∞ f := contDiff_norm_sq ℝ
  obtain ⟨hs,hz,_⟩ := extension_smooth w e
  obtain ⟨M,hM⟩ := ((Set.finite_Iic n).image (fun i => ‖iteratedFDeriv ℝ i f 0‖)).bddAbove
  have hj : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h := norm_iteratedFDeriv_comp_le hs hn hj 0 (C := 0) (D := max M 1)
    (fun i _ => by simp [f,hz]) (fun i hi hi' =>
      (show ‖iteratedFDeriv ℝ i f 0‖ ≤ M from hM ⟨i,hi',rfl⟩).trans
        ((le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (by omega))))
  simpa [Function.comp_def,f] using h

theorem taylor (n : ℕ) :
    iteratedFDeriv ℝ n (field (flat w e)) 0 =
      iteratedFDeriv ℝ n (fun z : ℂ => Complex.I*z) 0 ∧
    iteratedFDeriv ℝ n (field (-flat w e)) 0 =
      iteratedFDeriv ℝ n (fun z : ℂ => Complex.I*z) 0 := by
  let g (z : ℂ) := flat w e (‖z‖^2)
  let r (z : ℂ) := g z • z
  let J (z : ℂ) := Complex.I*z
  have hg : ContDiff ℝ ∞ g := (extension_smooth w e).1.comp (contDiff_norm_sq ℝ)
  have hi : ContDiff ℝ ∞ (id : ℂ → ℂ) := contDiff_id
  have hj : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hJ : ContDiff ℝ n J := contDiff_const.mul contDiff_id
  have hr : ContDiff ℝ n r := (hg.smul hi).of_le hj
  have hz : iteratedFDeriv ℝ n r 0 = 0 := by
    have h := norm_iteratedFDeriv_smul_le hg hi 0 hj
    have h' (i : ℕ) : iteratedFDeriv ℝ i g 0 = 0 := radial_flat w e i
    simp only [h',norm_zero,mul_zero,zero_mul,Finset.sum_const_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have h₁ : field (flat w e) = r + J := by
    funext z; simp [field,r,g,J,Complex.real_smul,add_mul]
  have h₂ : field (-flat w e) = -r + J := by
    funext z; simp [field,r,g,J,Complex.real_smul,add_mul]
  rw [h₁,h₂,iteratedFDeriv_add hr hJ,iteratedFDeriv_add (f := -r) hr.neg hJ,iteratedFDeriv_neg]
  simp only [Pi.add_apply,Pi.neg_apply,hz,neg_zero,zero_add,J,and_self]


theorem line_double {r : ℝ} (hr : 0 < r) (hz : flat w e (r^2) = 0) :
    deriv (line (flat w e)) r = 0 ∧ 0 < deriv (deriv (line (flat w e))) r ∧
    deriv (line (-flat w e)) r = 0 ∧ deriv (deriv (line (-flat w e))) r < 0 := by
  have h : line (flat w e) = fun t : ℝ => profile w e (1/t^2) * t := by
    funext t
    by_cases ht : t = 0
    · simp [line,ht]
    simp [line,flat_pos w e (sq_pos_of_ne_zero ht)]
  have h' : line (-flat w e) = -line (flat w e) := by funext t; simp [line]
  have he := inverted_double w e hr (by simpa [flat_pos w e (pow_pos hr 2)] using hz)
  have hn : deriv (-line (flat w e)) = -deriv (line (flat w e)) := funext fun _ => deriv.neg
  rw [h',hn,deriv.neg,h]
  simpa only [Pi.neg_apply,neg_eq_zero,neg_neg_iff_pos] using And.intro he.1 (And.intro he.2 he)

end Plane.Puncture
