import Plane.FocusTurn

/-! # Counting complete periodic orbits by positive fixed points -/

noncomputable section
namespace Plane.Return.Focus
open Filter Topology Set Real
open Plane.Cutoff (spin spin_norm spin_return)

namespace Model
variable {R : Bool → ℝ → ℝ} (h : Model R)

theorem next_hit {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (he : h.flow.run r t = s) : ∃ n : ℕ, 0 < n ∧ t = n * (2*π) := by
  have hh := h.from_axis hr.le t
  rw [he,Complex.norm_real,Real.norm_of_nonneg hs.le,spin] at hh
  have hex : Complex.exp (t*Complex.I) = 1 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
    rw [mul_one,← hh]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hex
  have heq : t = (k:ℝ) * (2*π) := by
    apply Complex.ofReal_injective
    push_cast
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hk]; ring
  have hkp : 0 < k := by
    have : 0 < (k : ℝ) := pos_of_mul_pos_left (heq ▸ ht) two_pi_pos.le
    exact_mod_cast this
  exact ⟨k.toNat,by omega,by rw [heq,← Int.cast_natCast,Int.toNat_of_nonneg hkp.le]⟩

theorem first {a : ℝ} (ha : 0 < a) : (h.sectionData ha).First := by
  intro r hr t ht s hs he
  obtain ⟨n,hn,htn⟩ := h.next_hit hr.1 hs ht.1 he
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact (not_le.mpr (show t < 2*π from ht.2)) (htn ▸ le_mul_of_one_le_left two_pi_pos.le h1)

theorem iterate {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < h.P^[n] r ∧ h.flow.run r (n * (2*π)) = (h.P^[n] r : ℂ) := by
  induction n with
  | zero => simp [hr,h.flow.start]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,h.flow.evolve _ _ _ (by positivity) two_pi_pos.le
       (h.live _ _),ih.2,h.from_axis ih.1.le,spin_return,Function.iterate_succ_apply']
    exact ⟨h.norm_pos (by simpa using ih.1.ne') _,rfl⟩

theorem fixed_of_return {r : ℝ} (hr : 0 < r) (hp : h.flow.Returns ↑r) : h.P r = r := by
  obtain ⟨t,ht,_,he⟩ := hp
  obtain ⟨n,hn,htn⟩ := h.next_hit hr hr ht he
  rw [htn,(h.iterate hr n).2,Complex.ofReal_inj] at he
  rcases lt_trichotomy (h.P r) r with hlt|hfix|hgt
  · have hm : StrictAnti (fun i : ℕ => h.P^[i] r) := by
      apply strictAnti_nat_of_succ_lt
      intro i
      induction i with
      | zero => exact hlt
      | succ i ih =>
        simpa only [Function.iterate_succ_apply'] using (show h.P _ < h.P _ from h.ordered (h.iterate hr (i+1)).1.le ih two_pi_pos.le)
    exact ((hm hn).ne he).elim
  · exact hfix
  · have hm : StrictMono (fun i : ℕ => h.P^[i] r) := by
      apply strictMono_nat_of_lt_succ
      intro i
      induction i with
      | zero => exact hgt
      | succ i ih =>
        simpa only [Function.iterate_succ_apply'] using (show h.P _ < h.P _ from h.ordered (h.iterate hr i).1.le ih two_pi_pos.le)
    exact ((hm hn).ne' he).elim

/-- The inverse-radius equation includes the zero solution at the end
corresponding to infinite radius. -/
def V (u t : ℝ) := h.U (√(1/u)) t

theorem V_turn (i : Bool) {u : ℝ} (hu : 0 < u) :
    Turn (R i) (R (!i)) (if i then 1 else -1) u (h.V u) := by
  have ht := h.turn i (sqrt_pos_of_pos (show 0 < 1/u by positivity))
  rw [sq_sqrt (by positivity),one_div_one_div] at ht
  exact ht

theorem cover_periodic {Q : ℝ → ℝ} (hq : ∀ u > 0, Q u = h.V u (2*π)) :
    {C | Periodic h.flow C} ⊆ (fun u : ℝ => orbit h.flow (↑(√(1/u)))) ''
      {u | 0 < u ∧ Q u = u} := by
  rintro C ⟨z,hz,hp,rfl⟩
  obtain ⟨t,ht,he⟩ := h.hit_axis z
  let r := ‖h.flow.run z t‖
  have hr : 0 < r := h.norm_pos (norm_pos_iff.mpr hz) t
  obtain ⟨hp',he'⟩ := orbit_periodic hp (show ↑r ∈ orbit h.flow z from
    ⟨t,ht.1,h.live z t,he⟩)
  have hinv : 0 < 1/r^2 := by positivity
  have hs : √(1/(1/r^2)) = r := by rw [one_div_one_div,sqrt_sq hr.le]
  refine ⟨1/r^2,⟨hinv,?_⟩,by dsimp; rw [hs]; exact he'⟩
  rw [hq _ hinv,V,hs]
  exact congrArg (fun x : ℝ => 1/x^2) (h.fixed_of_return hr hp')

end Model

variable {p : ℕ → Bool} {S H : Bool → ℝ → ℝ} {i : Bool}

theorem Scores.finite_of_analytic (hs : Scores p S H) (hc : ContDiff ℝ 1 (coeff (score S H)))
    (hp : ∀ᶠ n in atTop, p n = i) {Q : ℝ → ℝ}
    (ha : AnalyticOnNhd ℝ Q (Ici 0))
    (hq : ∀ u > 0, Q u = (hs.model hc).V u (2*π)) :
    {C | Periodic (hs.model hc).flow C}.Finite := by
  have he : ∀ᶠ u in atTop, (if i then (1:ℝ) else -1)*u < (if i then (1:ℝ) else -1)*Q u := by
    filter_upwards [hs.strict hp,eventually_gt_atTop 0] with u h hu
    rw [hq u hu]
    exact h _ _ ((hs.model hc).V_turn i hu)
  exact ((finite_fixed ha he).image _).subset ((hs.model hc).cover_periodic hq)

end Plane.Return.Focus
