import Plane.PoleProjectRoots
import Plane.FoliateInterval

/-!
# Transporting a nonvanishing test between radial samples

The minimum and maximum can meet zero only over the projected cuts.
The two signs are allowed to vary between different open intervals.
-/
noncomputable section
namespace Plane.Isolates.Level.Project
open Set Foliate.Grid
open BlowupJet.Axis (Labels)

def lower (p : Code) (c t : ℝ) := sInf ((fun u => c * run p t u) '' unit)

theorem lowest (p : Code) (c t : ℝ) : ∃ u ∈ unit, c * run p t u = lower p c t ∧
    IsMinOn (fun v => c * run p t v) unit u := by
  let f := fun v => c * run p t v
  have hc : Continuous f := continuous_const.mul
    ((run_cont p).comp (continuous_const.prodMk continuous_id))
  have hs := (isCompact_Icc (a := (0:ℝ)) (b := 1)).image hc
  obtain ⟨u,hu,he⟩ := hs.sInf_mem ((nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)).image f)
  exact ⟨u,hu,he,isMinOn_iff.mpr (fun v hv => he.trans_le (csInf_le hs.bddBelow ⟨v,hv,rfl⟩))⟩

variable {p A B r : Code} {L : Labels} {c t x : ℝ}

theorem cut (h : CheckRegular p A B r 0)
    (hr : Roots (weight r) (fun t => run r t 0) L)
    (hc : c ≠ 0) (hz : lower p c t = 0) : t ∈ cuts L := by
  obtain ⟨u,hu,he,hm⟩ := lowest p c t
  have hp := (mul_eq_zero.mp (he.trans hz)).resolve_left hc
  have hd : u * (1-u) * slope p t u = 0 := by
    rcases hu.1.eq_or_lt with hf|h₁
    · simp [← hf]
    rcases hu.2.eq_or_lt with hf|h₂
    · simp [hf]
    have hh := (hm.isLocalMin (Icc_mem_nhds h₁ h₂)).hasDerivAt_eq_zero
      ((run_hasDeriv p t u).const_mul c)
    rw [(mul_eq_zero.mp hh).resolve_left hc,mul_zero]
  have hk := h.out t u
  rw [Regular,hp,hd,zero_mul,zero_mul,zero_add,pow_zero,one_mul] at hk
  obtain ⟨v,hv,ht,_⟩ := (hr.iff (Degree.code r 0).2 t).mp hk.symm
  exact .inr ⟨v,hv,ht.symm⟩


theorem transport (h : CheckRegular p A B r 0)
    (hr : Roots (weight r) (fun t => run r t 0) L)
    (hs : Same L t x) (hx : ∀ u ∈ unit, run p x u ≠ 0) : ∀ u ∈ unit, run p t u ≠ 0 := by
  have hx' : Continuous (run p x) := (run_cont p).comp (continuous_const.prodMk continuous_id)
  have hz : (0:ℝ) ∈ unit := left_mem_Icc.mpr zero_le_one
  let c := run p x 0
  have hc : c ≠ 0 := hx 0 hz
  have hp : 0 < lower p c x := by
    obtain ⟨v,hv,he,_⟩ := lowest p c x
    rw [← he]
    rcases hc.lt_or_gt with hneg|hpos
    · apply mul_pos_of_neg_of_neg hneg
      by_contra! hv'
      obtain ⟨y,hy,hy'⟩ := isPreconnected_Icc.intermediate_value hz hv hx'.continuousOn
        (show (0:ℝ) ∈ Icc _ _ from ⟨hneg.le,hv'⟩)
      exact hx y hy hy'
    apply mul_pos hpos
    by_contra! hv'
    obtain ⟨y,hy,hy'⟩ := isPreconnected_Icc.intermediate_value hv hz hx'.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨hv',hpos.le⟩)
    exact hx y hy hy'
  have hl : Continuous (lower p c) := isCompact_Icc.continuous_sInf
    (f := fun y z => c * run p y z) (continuous_const.mul (run_cont p))
  have ht : -lower p c t < 0 :=
    (hs.compare hl.neg (fun a ha => cut h hr hc (neg_eq_zero.mp ha))).mpr (neg_lt_zero.mpr hp)
  intro u hu hu'
  obtain ⟨v,hv,he,hm⟩ := lowest p c t
  have hh := (neg_lt_zero.mp ht).trans_le (he.symm.trans_le (hm hu))
  simp [hu'] at hh

end Plane.Isolates.Level.Project
