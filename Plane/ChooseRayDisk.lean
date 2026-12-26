import Plane.ChooseRaySearch

/-! # A common certified disk for isolation and transversality -/
namespace Plane.ChooseRay
open Isolates Euler Euler.Net Monodromy Evolution Filter Set
open Escape (coords)

variable {q : Tails} {A : ℕ → ℕ → ℕ → Prop} {e n : ℕ} {s : Bool}
  {p : Isolates.Series} {F : ℂ → ℂ} {f b : Evolution ℂ}

/-- The degree k lower bound for the polynomial dominates the
degree k+1 remainder throughout the selected closed disk. -/
def Guard (q : Tails) (A : ℕ → ℕ → ℕ → Prop) (e n : ℕ) :=
  ∃ m k d C, A e m k ∧ q e k d C ∧ m < n ∧ d ≤ n ∧ C ≤ n

theorem guard_re (hq : Tails.Enumerable q)
    (hA : REPred (fun y : ℕ × ℕ × ℕ => A y.1 y.2.1 y.2.2)) :
    REPred (fun y : ℕ × ℕ => Guard q A y.1 y.2) := by
  let P (y : ℕ × ℕ) (w : ℕ × ℕ × ℕ × ℕ) :=
    A y.1 w.1 w.2.1 ∧ q y.1 w.2.1 w.2.2.1 w.2.2.2 ∧
    w.1 < y.2 ∧ w.2.2.1 ≤ y.2 ∧ w.2.2.2 ≤ y.2
  apply (enum_exists (P := P) ?_).of_eq
  · intro i; simp only [Guard,P,Prod.exists]
  have hi := Primrec.fst (α := ℕ × ℕ) (β := ℕ × ℕ × ℕ × ℕ)
  have hw := Primrec.snd (α := ℕ × ℕ) (β := ℕ × ℕ × ℕ × ℕ)
  have he := Primrec.fst.comp hi
  have hn := Primrec.snd.comp hi
  have hm := Primrec.fst.comp hw
  have hk := Primrec.fst.comp (Primrec.snd.comp hw)
  have hd := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hw))
  have hC := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hw))
  unfold Tails.Enumerable at hq
  have hu := Euler.pre hA (he.pair (hm.pair hk))
  have hv := Euler.pre hq (he.pair (hk.pair (hd.pair hC)))
  exact both hu (both hv (both (Primrec.nat_lt.comp hm hn).computablePred.to_re
    (both (Primrec.nat_le.comp hd hn).computablePred.to_re
      (Primrec.nat_le.comp hC hn).computablePred.to_re)))

theorem Guard.sound (ht : Tails.Bounds q e (pointField F) p)
    (ha : ∀ m k, A e m k → ∀ z, 0 < ‖z‖ → ‖z‖ < rad m → ‖z‖^k ≤ ‖p.partialSum (k+1) z‖)
    (hg : Guard q A e n) : ∀ z, z ≠ 0 → ‖z‖ ≤ rad n → F z ≠ 0 := by
  obtain ⟨m,k,d,C,hA,hq,hm,hd,hC⟩ := hg
  intro z hz hr he
  have hp : 0 < ‖coords z‖ := norm_pos_iff.mpr ((map_ne_zero_iff coords coords.injective).mpr hz)
  have hb := (norm_coords _).trans hr
  have hl : rad n < rad m := one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_left (Nat.cast_lt.mpr hm) _)
  have hl' := ha _ _ hA _ hp (hb.trans_lt hl)
  have hu := ht.bound _ _ _ hq _ (hb.trans (rad_anti hd))
  have hzero : pointField F (coords z) = 0 := by simp [pointField,he]
  rw [hzero,zero_sub,norm_neg,pow_succ] at hu
  have hc : (C:ℝ) * ‖coords z‖ < 1 := by
    apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg C)).trans_lt
    rw [rad,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul]
    exact (Nat.cast_le.mpr hC).trans_lt (lt_add_one _)
  linarith [mul_lt_mul_of_pos_left hc (pow_pos hp k)]

theorem guard_complete (ht : Tails.Bounds q e (pointField F) p)
    (ha : ∃ m k, A e m k) : ∀ᶠ n in atTop, Guard q A e n := by
  obtain ⟨m,k,hA⟩ := ha
  obtain ⟨d,C,hq⟩ := ht.total k
  filter_upwards [eventually_gt_atTop m,eventually_ge_atTop d,eventually_ge_atTop C] with n hm hd hC
  exact ⟨m,k,d,C,hA,hq,hm,hd,hC⟩

theorem isolated_coords (hz : pointField F 0 = 0)
    {R : ℝ} (hR : 0 < R) (hi : ∀ z, z ≠ 0 → ‖z‖ < R → F z ≠ 0) :
    Isolated (pointField F) := by
  refine ⟨hz,R/2,half_pos hR,fun z hr he => ?_⟩
  by_contra hn
  have hn' : coords.symm z ≠ 0 := (map_ne_zero_iff coords.symm coords.symm.injective).mpr hn
  exact hi _ hn' ((norm_uncoords z).trans_lt (by linarith))
    ((map_eq_zero_iff coords coords.injective).mp he)

structure Chosen (f b : Evolution ℂ) (F : ℂ → ℂ) (n : ℕ) (s : Bool) : Prop where
  forward : Disk f b F 1 (rad n)
  backward : Disk b f (-F) 1 (rad n)
  strict : ∀ r ∈ Ioc 0 (rad n), 0 < orient s (Cycle.speed F 1 (Slit.pt 1 r))

theorem chosen (hr : f.Reverses b) (hd : f.Solves F) (hb : b.Solves (-F))
    (hc : Continuous F) (ha : AnalyticAt ℝ F 0)
    (hf : NoDirection f) (hback : NoDirection b)
    (hi : ∀ z, z ≠ 0 → ‖z‖ ≤ rad n → F z ≠ 0)
    (hs : ∀ r ∈ Ioc 0 (rad n), 0 < orient s (Cycle.speed F 1 (Slit.pt 1 r))) :
    Chosen f b F n s := by
  have hn : Regular F 1 (rad n) := by
    intro r hu h
    have h' := hs r hu
    simp [h,orient] at h'
  have hn' : Regular (-F) 1 (rad n) := by
    intro r hu
    simpa [Cycle.speed] using hn r hu
  exact ⟨⟨hr,hd,hc,ha,fun z hz ht => hi z hz ht.le,norm_one,hn,hf⟩,
    ⟨hr.symm,hb,hc.neg,ha.neg,fun z hz ht => neg_ne_zero.mpr (hi z hz ht.le),
       norm_one,hn',hback⟩,hs⟩

end Plane.ChooseRay
