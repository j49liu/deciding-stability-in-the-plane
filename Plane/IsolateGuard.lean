import Plane.IsolateSector

/-! # Soundness and completeness of a certified isolation radius -/
noncomputable section
namespace Plane.Isolates.Level
open Euler.Net Set Filter

def Sector (s : Side) (n T d : ℕ) :=
  ∃ x, 1 < read x * ((d:ℝ)+1) ∧ Pass (squares s n T) n x

def Guard (n T d : ℕ) := ∀ s : Side, Sector s n T d

variable {n T d : ℕ} {g : Graph} {F : Pt → Pt} {p : Series} {e : ℕ}

lemma sq_bounds (z : Pt) :
    ‖z‖^2 ≤ z 0 ^ 2 + z 1 ^ 2 ∧ z 0 ^ 2 + z 1 ^ 2 ≤ 2*‖z‖^2 := by
  have he (i : Fin 2) : z i ^ 2 ≤ ‖z‖^2 :=
    sq_le_sq.mpr ((norm_le_pi_norm z i).trans (le_abs_self _))
  refine ⟨?_,by linarith [he 0,he 1]⟩
  rw [norm_point]
  rcases le_total |z 1| |z 0| with h|h
  · rw [max_eq_left h,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem Guard.sound (h : Guard n T d) (z : Pt) (hz : 0 < ‖z‖)
    (ht : ‖z‖ < 1 / ((d:ℝ)+1)) :
    ‖z‖^n ≤ ‖polynomial read n T z‖ := by
  obtain ⟨s,u,hu,he⟩ := axis_covers hz
  obtain ⟨x,hx,hp⟩ := h s
  have hl := (hp.sound (squares_degree _ _ _)).2 ‖z‖
    ⟨hz,ht.trans ((div_lt_iff₀ (by positivity)).mpr hx)⟩ u hu
  rw [squares,component_eq,component_eq,he,mul_comm 2 n,pow_mul] at hl
  have hsq := hl.trans_le (sq_bounds _).2
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by linarith)

private theorem strict_growth (hf : HasFPowerSeriesAt F p 0)
    {m : ℕ} {c : ℝ} (hc : 0 < c) (hg : Lower F m c) (k : ℕ) :
    ∃ r > (0:ℝ), ∀ z, 0 < ‖z‖ → ‖z‖ < r →
      ((k+2:ℕ):ℝ) * ‖z‖^(m+1) < ‖p.partialSum (m+1+1) z‖ := by
  obtain ⟨r,hr,hg⟩ := hg
  obtain ⟨s,hs,hh⟩ := small_tail hf (m+1)
  refine ⟨min (min r s) (c / (((k+2:ℕ):ℝ)+1)),lt_min (lt_min hr hs) (by positivity),
    fun z hz ht => ?_⟩
  obtain ⟨⟨ha,hb⟩,hd⟩ := (and_congr_left' lt_min_iff).mp (lt_min_iff.mp ht)
  have hm := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp hd)
    (pow_pos hz m)
  have he := hh z hb
  have hn := norm_le_norm_add_norm_sub (p.partialSum (m+1+1) z) (F z)
  rw [norm_sub_rev] at hn
  rw [pow_succ] at he ⊢
  linarith [hg z hz ha,mul_nonneg (pow_nonneg hz.le m) hz.le]

theorem guard_exists (h : Program read g e F p) (hi : Isolated F) :
    ∃ n T d, Valid g e n T ∧ Guard n T d := by
  obtain ⟨m,c,hc,hg⟩ := lojasiewicz F h.expansion.analyticAt hi
  obtain ⟨T,ht⟩ := h.obtain_table (m+1)
  have hs (s : Side) : Enough (squares s (m+1) T) (m+1) := by
    intro k
    obtain ⟨r,hr,he⟩ := strict_growth h.expansion hc hg k
    refine ⟨r,hr,fun t hu u hv => ?_⟩
    have hn := axis_norm s hu.1 hv
    have hp := he (axis s t u) (hn.symm ▸ hu.1) (hn.symm ▸ hu.2)
    rw [hn] at hp
    rw [level,squares,component_eq,component_eq,h.eval_table ht,sub_pos,
      mul_comm 2 (m+1),pow_mul]
    have hpos : 0 < ((k+2:ℕ):ℝ) * t^(m+1) := mul_pos (by positivity) (pow_pos hu.1 _)
    have hl := (pow_lt_pow_left₀ hp hpos.le (show (2:ℕ) ≠ 0 by decide)).trans_le (sq_bounds _).1
    rw [mul_pow] at hl
    have hk : ((k+2:ℕ):ℝ) ≤ ((k+2:ℕ):ℝ)^2 := by push_cast; nlinarith
    exact (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans_lt hl
  have hv : ∀ᶠ d in atTop, Guard (m+1) T d := by
    unfold Guard
    apply eventually_all.mpr
    intro s
    obtain ⟨P,hP⟩ := squares_bi s (m+1) T
    obtain ⟨x,hx⟩ := (hs s).pass P hP
    have hp := (hx.sound (squares_degree _ _ _)).1
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / read x))]
      with d hd
    exact ⟨x,(div_lt_iff₀' hp).mp (hd.trans (lt_add_one _)),hx⟩
  obtain ⟨d,hv⟩ := hv.exists
  exact ⟨m+1,T,d,ht,hv⟩

end Plane.Isolates.Level
