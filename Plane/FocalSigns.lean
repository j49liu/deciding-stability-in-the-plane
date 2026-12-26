import Plane.FocalLimit
import Plane.CenterAlgorithms

/-! # The sign and center criteria for an analytic field with linear part J -/
noncomputable section
namespace Plane.Focal
open Return Return.Rotation Filter Real Topology

variable {α : Type} {A : Subalgebra ℚ (α → ℝ)} {F : ℕ → Vector α}
    {V : ℕ → Scalar α} {c : ℕ → α → ℝ} {a : α}
    {f : ℂ → ℂ} {h : Return.Rotation.Field f} {p : Series} {n : ℕ}

/-- Index focal quantities by the corresponding return coefficient.
The displacement has zero constant term. -/
def focal (c : ℕ → α → ℝ) (a : α) : ℕ → ℝ
  | 0 => 0
  | n+1 => c n a

theorem Recursion.coefficient (q : Recursion A F V c) (hf : Taylor F a f)
    (m : MapData h) (hp : HasFPowerSeriesAt (fun r => m.P r - r) p 0)
    (hz : Prefix p n) : p.coeff n = π * focal c a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hc : p.coeff 0 = m.P 0 - 0 := hp.coeff_zero 1
      simp [hc,m.zero,focal]
    | succ n =>
      have he (i : ℕ) (hi : i < n) : c i a = 0 := by
        have hk := ih (i+1) (by omega) (fun j hj => hz j (by omega))
        rw [hz (i+1) (by omega),focal] at hk
        exact (mul_eq_zero.mp hk.symm).resolve_left pi_pos.ne'
      exact tendsto_nhds_unique (quotient hp hz) (q.displacement hf m he)

theorem Recursion.tests (q : Recursion A F V c) (hf : Taylor F a f)
    (m : MapData h) (hp : HasFPowerSeriesAt (fun r => m.P r - r) p 0) :
    Tests p (fun i => focal c a i = 0) (fun i => focal c a i < 0)
      (fun i => 0 < focal c a i) := by
  intro i hi
  rw [q.coefficient hf m hp hi]
  refine ⟨by simp [pi_pos.ne'],?_,(mul_pos_iff_of_pos_left pi_pos).symm⟩
  simpa using (show π * focal c a i < π*0 ↔ focal c a i < 0 from mul_lt_mul_iff_right₀ pi_pos).symm

theorem Recursion.signs (q : Recursion A F V c) (hf : Taylor F a f)
    (h : Return.Rotation.Field f) :
    (ODE.LAS f ↔ ∃ n, (∀ i < n, focal c a i = 0) ∧ focal c a n < 0) ∧
    (¬ODE.LS f ↔ ∃ n, (∀ i < n, focal c a i = 0) ∧ 0 < focal c a n) := by
  obtain ⟨m⟩ := h.analytic_map
  obtain ⟨b,S,_⟩ := m.section_exists
  obtain ⟨p,hp⟩ : AnalyticAt ℝ (fun r => m.P r - r) 0 := m.analytic.sub analyticAt_id
  have t := q.tests hf m hp
  have hs := sign_tests S.germ hp
  have hl := LocalFlow.realizes_lip h.lip h.zero
  have hl' : ODE.LS f ↔ LS m.P := hl.ls.symm.trans S.ls_iff
  have hl'' : ODE.LAS f ↔ LAS m.P := hl.las.symm.trans S.las_iff
  rw [hl',hl'',hs.1,hs.2]
  constructor
  · apply exists_congr
    intro n
    rw [t.prefix n]
    exact and_congr_right fun hn => (t n hn).2.1.symm
  · apply exists_congr
    intro n
    rw [t.prefix n]
    exact and_congr_right fun hn => (t n hn).2.2.symm

theorem Recursion.center (q : Recursion A F V c) (hf : Taylor F a f)
    (h : Return.Rotation.Field f) :
    Center (flow h) ↔ ∀ n, c n a = 0 := by
  obtain ⟨m⟩ := h.analytic_map
  obtain ⟨b,S,_⟩ := m.section_exists
  obtain ⟨p,hp⟩ : AnalyticAt ℝ (fun r => m.P r - r) 0 := m.analytic.sub analyticAt_id
  have t := q.tests hf m hp
  constructor
  · intro hc
    obtain ⟨_,_,_,_,hs,ha,_,hi⟩ := h.returns
    have hs' := (hs.mp (hi.mpr hc)).1
    have ha' := (ha.mp (hi.mpr hc)).1
    have he (k : ℕ) : focal c a k = 0 := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        rcases lt_trichotomy (focal c a k) 0 with hlt|he|hgt
        · exact (ha' ((q.signs hf h).1.mpr ⟨k,ih,hlt⟩)).elim
        · exact he
        · exact ((q.signs hf h).2.mpr ⟨k,ih,hgt⟩ hs').elim
    exact fun n => he (n+1)
  · intro he
    have hz : p = 0 := by
      ext n : 1
      exact FormalMultilinearSeries.coeff_eq_zero.mp
        (((t.prefix (n+1)).mp (by intro i _; cases i <;> simp [focal,he])) n (by omega))
    apply center_of_near S
    rw [near_iff]
    filter_upwards [(hp.locally_zero_iff.mpr hz).filter_mono nhdsWithin_le_nhds]
      with r hr using sub_eq_zero.mp hr

/-- The cutoff is uniform over all parameter specializations and fields
with these jets. No bound is assumed on the number of focal computations. -/
theorem Recursion.cutoff [IsNoetherianRing A] (q : Recursion A F V c) :
    ∃ N : ℕ, ∀ a : α, ∀ f : ℂ → ℂ, Taylor F a f → ∀ h : Return.Rotation.Field f,
      Center (flow h) ↔ ∀ i < N, c i a = 0 := by
  obtain ⟨N,hN⟩ := Return.Rotation.finite_prefix (R := A) fun i => ⟨c i,q.coeff i⟩
  refine ⟨N,fun a f hf h => (q.center hf h).trans ⟨fun h i _ => h i,?_⟩⟩
  exact hN ((Pi.evalRingHom (fun _ : α => ℝ) a).comp A.val.toRingHom)

end Plane.Focal
