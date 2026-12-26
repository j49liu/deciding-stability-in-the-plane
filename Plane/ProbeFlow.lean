import Plane.ProbeFlowDefs

/-! # Correctness and coverage of local evaluation boxes -/

namespace Plane.Euler.Net
open Scalar.Numeric Set Metric

variable {f : Evolution Pt} {F : Pt → Pt} {o : Oracle} {e i j w d : ℕ}
    {x : Pt} {s : ℝ} {t : QCode}

private theorem time_box {L : ℕ} (hd : 0 < d) (hs : 0 ≤ s)
    (ht : |s - val (rat L d)| ≤ 1/(d:ℝ)) :
    s - ((L-1:ℕ):ℝ)*(1/d) ∈ Icc (0:ℝ) (2/d) := by
  rw [rat_val,abs_le] at ht
  cases L with
  | zero =>
    simp only [Nat.cast_zero,zero_div,sub_zero,Nat.zero_sub,zero_mul] at *
    exact ⟨hs,ht.2.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩
  | succ L =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,add_div] at *
    rw [← mul_div_assoc,mul_one]
    have htwo : (2:ℝ)/d = 1/d+1/d := by rw [← add_div]; norm_num
    constructor <;> linarith

private theorem doubled {M H : ℕ} (hd : 0 < d) (hm : 8*M ≤ d) (he : 8*B M H ≤ d) :
    Small M H (2/(d:ℝ)) := by
  have h₁ : 8*(M:ℝ) ≤ d := by exact_mod_cast hm
  have h₂ : 8*(B M H:ℝ) ≤ d := by exact_mod_cast he
  refine ⟨by positivity,?_,?_⟩ <;> field_simp <;> linarith

theorem probe_sound (hf : Traces f F) (hv : Accurate o e F) (hp : Probe o e i j t w d)
    (hx : ‖x-pt i‖ ≤ 1/(d:ℝ)) (hs : 0 ≤ s) (ht : |s-val t| ≤ 1/(d:ℝ)) :
    f.live x s ∧ ‖f.run x s - pt j‖ ≤ 1/(w:ℝ) := by
  obtain ⟨R,M,H,L,hb,hd,hm,he,hL,rfl,hw,herr,htrial⟩ := hp
  let u := ((L-1:ℕ):ℝ)*(1/d)
  have hu : 0 ≤ u := by unfold u; positivity
  have ha : s-u ∈ Icc (0:ℝ) (2/d) := time_box hd hs ht
  obtain ⟨hl,hz⟩ := check_trial hf (valid hv) hb hd (by omega : 4*M ≤ d)
    (by omega : 4*B M H ≤ d) ((Nat.sub_le L 1).trans hL) hx htrial
  change ‖f.run x u - pt j‖ ≤ (B M H:ℝ)/d at hz
  have hj : ‖pt j‖ < R := by
    obtain ⟨xs,_,hk,_,hh⟩ := htrial
    rw [← hk]
    exact hh _ (Nat.lt_succ_self _)
  have hz' : ‖f.run x u‖ ≤ (R:ℝ)+1/4 := by
    have hh : (B M H:ℝ)/d ≤ 1/4 := by
      have : 8*(B M H:ℝ) ≤ d := by exact_mod_cast he
      field_simp
      linarith
    linarith [norm_le_norm_sub_add (f.run x u) (pt j)]
  obtain ⟨hl',hr⟩ := segment hf (hv.bounds R M hb) (doubled hd hm he) hz'
  have hsum := (f.existence x u (s-u) hu ha.1).mpr ⟨hl,Evolution.live_mono hl' ha⟩
  rw [← add_sub_cancel u s]
  refine ⟨hsum,?_⟩
  rw [f.evolve _ _ _ hu ha.1 hsum]
  have hp' := (hr _ ha).trans (mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg M))
  have hd' : (w:ℝ)*(2*M + B M H) ≤ d := by exact_mod_cast herr
  have hb' : M*(2/(d:ℝ)) + (B M H:ℝ)/d ≤ 1/(w:ℝ) := by
    field_simp
    linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f.run x u) _).trans ((add_le_add hp' hz).trans hb')

theorem probe_complete (hf : Traces f F) (hv : Accurate o e F) (hw : 0 < w)
    (hs : 0 ≤ s) (hl : f.live x s) :
    ∃ i j t d, 0 < d ∧ Probe o e i j t w d ∧ ‖x-pt i‖ < 1/(d:ℝ) ∧ |s-val t| < 1/(d:ℝ) := by
  have ho : IsOpen {y | f.live y s} := f.domain.preimage
    (continuous_id.prodMk (continuous_const (y := s)))
  obtain ⟨r,hr,hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hl)
  obtain ⟨R,hR⟩ := cylinder (isCompact_closedBall x r) (f := f) (T := s) hc
  obtain ⟨M,hM⟩ := hv.get (R+1)
  obtain ⟨H,hH⟩ := exists_nat_gt s
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
  let d := n+1 + 8*M + 8*B M H + w*(2*M + B M H)
  have hd : 0 < d := by unfold d; omega
  have hmd : 8*M ≤ d := by unfold d; omega
  have hed : 8*B M H ≤ d := by unfold d; omega
  have hnd : n+1 ≤ d := by unfold d; omega
  have hd' : (0:ℝ) < d := by positivity
  have hrd : (1:ℝ)/d < r := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnd : (n:ℝ)+1 ≤ d)) hn
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp dense x (1/(d:ℝ)) (by positivity)
  have hi' : pt i ∈ closedBall x r := mem_closedBall.mpr
    (by rw [dist_comm]; exact (hi.trans hrd).le)
  let L := ⌊s*d⌋₊
  have hlo : (L:ℝ) ≤ s*d := Nat.floor_le (by positivity)
  have hhi : s*d < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hL : L ≤ H*d := by
    exact_mod_cast hlo.trans (mul_le_mul_of_nonneg_right hH.le hd'.le)
  have hL' : L-1 ≤ H*d := (Nat.sub_le L _).trans hL
  have hus : ((L-1:ℕ):ℝ)*(1/d) ≤ s := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hd']
    exact le_trans (by exact_mod_cast Nat.sub_le L 1) hlo
  obtain ⟨j,hj,_⟩ := make_trial hf (valid hv) hM hd (by omega : 4*M ≤ d)
    (by omega : 4*B M H ≤ d) hL' (i := i)
    (fun u hu => hR _ hi' _ ⟨hu.1,hu.2.trans hus⟩)
  refine ⟨i,j,rat L d,d,hd,⟨R+1,M,H,L,hM,hd,hmd,hed,hL,rfl,hw,by unfold d; omega,hj⟩,?_,?_⟩
  · rwa [dist_eq_norm] at hi
  · rw [rat_val,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd').mpr hlo)),
      sub_lt_iff_lt_add,← add_div,lt_div_iff₀ hd',add_comm]
    exact hhi

end Plane.Euler.Net
