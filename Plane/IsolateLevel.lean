import Plane.IsolateSparse

/-! # Propagating strict positivity along a certified interval of levels -/
noncomputable section
namespace Plane.Isolates.Level
open Set Filter Topology
open Plane.Focal.Exact (algebraicNames algebraic_range)

abbrev unit := Icc (0:ℝ) 1

private lemma diff_pow {u v δ : ℝ} (hu : u ∈ unit) (hv : v ∈ unit)
    (hd : |u-v| ≤ δ) (n : ℕ) : |u^n - v^n| ≤ n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    rw [show u^n*u - v^n*v = (u^n-v^n)*u + v^n*(u-v) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_nonneg (pow_nonneg hv.1 n)]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hu.2).trans ih)
      ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hv.1 hv.2)).trans hd)

theorem diff_bound (p : Code) {s t u v δ : ℝ}
    (hs : s ∈ unit) (ht : t ∈ unit) (hu : u ∈ unit) (hv : v ∈ unit)
    (hd : |s-t| ≤ δ) (he : |u-v| ≤ δ) :
    |run p s u - run p t v| ≤ bound p * δ := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [run_cons,run_cons,add_sub_add_comm,bound_cons,add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    let i := a.1
    let j := a.2.1
    let c := read a.2.2
    have h : |s^i * u^j - t^i * v^j| ≤ ((i+j:ℕ):ℝ) * δ := by
      rw [show s^i*u^j - t^i*v^j = (s^i-t^i)*u^j + t^i*(u^j-v^j) by ring,
        Nat.cast_add,add_mul]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hu.1 j),abs_of_nonneg (pow_nonneg ht.1 i)]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu.1 hu.2)).trans
        (diff_pow hs ht hd i)) ((mul_le_of_le_one_left (abs_nonneg _)
          (pow_le_one₀ ht.1 ht.2)).trans (diff_pow hu hv he j))
    have hc : |c| ≤ 1 + c^2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (c+1)],by nlinarith [sq_nonneg (c-1)]⟩
    rw [mul_assoc,mul_assoc,← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul hc h (abs_nonneg _) (by positivity)

def Grid (p : Code) (x : ℝ) (m b : ℕ) :=
  0 < (m:ℝ) ∧ read b * m = 1 ∧
    ∀ i < m+1, bound p < run p x ((i:ℝ) * read b) * m

theorem grid_sound {p : Code} {x : ℝ} {m b : ℕ} (h : Grid p x m b)
    (hx : x ∈ unit) (u : ℝ) (hu : u ∈ unit) : 0 < run p x u := by
  let i := ⌊u*m⌋₊
  have hi : i ≤ m := Nat.floor_le_of_le (mul_le_of_le_one_left h.1.le hu.2)
  have ha := Nat.floor_le (mul_nonneg hu.1 h.1.le)
  have hb := Nat.lt_floor_add_one (u*m)
  have hd : read b = 1 / (m:ℝ) := (eq_div_iff h.1.ne').mpr h.2.1
  have hv : (i:ℝ) * read b ≤ u := by
    rw [hd,← mul_div_assoc,mul_one,div_le_iff₀ h.1]
    exact ha
  have hb' : 0 < read b := hd ▸ one_div_pos.mpr h.1
  have he : |(i:ℝ)*read b-u| ≤ read b := by
    rw [abs_of_nonpos (sub_nonpos.mpr hv),neg_sub]
    apply (mul_le_mul_iff_left₀ h.1).mp
    rw [sub_mul,mul_assoc,h.2.1,mul_one]
    exact (sub_le_iff_le_add').mpr hb.le
  have hl := diff_bound p hx hx ⟨by positivity,hv.trans hu.2⟩ hu
    (by simp [hb'.le]) he
  have ht : bound p * read b < run p x ((i:ℝ) * read b) := by
    rw [hd,← mul_div_assoc,mul_one,div_lt_iff₀ h.1]
    simpa only [hd] using h.2.2 i (by omega)
  linarith [(abs_le.mp hl).2]

theorem grid_complete {p : Code} {x : ℝ} (h : ∀ u ∈ unit, 0 < run p x u) :
    ∃ m b, Grid p x m b := by
  have hc : Continuous (run p x) := (run_cont p).comp (continuous_const.prodMk continuous_id)
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hc.continuousOn
  obtain ⟨m,h₀⟩ := exists_nat_gt (max (bound p / run p x u) 0)
  obtain ⟨hk,hpos⟩ := max_lt_iff.mp h₀
  obtain ⟨b,hb⟩ := algebraicNames.rat (1 / (m:ℚ))
  have he : read b = 1 / (m:ℝ) := by simpa [read] using hb
  refine ⟨m,b,hpos,by rw [he,div_mul_cancel₀ _ hpos.ne'],fun i hi => ?_⟩
  have hi' : (i:ℝ) ≤ m := by exact_mod_cast (show i ≤ m by omega)
  have hh : (i:ℝ)*read b ∈ unit := by
    rw [he,← mul_div_assoc,mul_one]
    exact ⟨by positivity,(div_le_one hpos).mpr hi'⟩
  exact ((div_lt_iff₀' (h u hu)).mp hk).trans_le
    (mul_le_mul_of_nonneg_right (hm hh) hpos.le)

def margin (p : Code) (t : ℝ) := sInf (run p t '' unit)

theorem margin_min (p : Code) (t : ℝ) : ∃ u ∈ unit, run p t u = margin p t ∧
    IsMinOn (run p t) unit u := by
  have hct : Continuous (run p t) := (run_cont p).comp (continuous_const.prodMk continuous_id)
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).image hct
  obtain ⟨u,hu,he⟩ := hc.sInf_mem
    ((nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)).image _)
  exact ⟨u,hu,he,isMinOn_iff.mpr (fun y hy => he.trans_le (csInf_le hc.bddBelow ⟨y,hy,rfl⟩))⟩

def Regular (p A B R : Code) (j : ℕ) (t u : ℝ) :=
  run p t u * run A t u + (u * (1-u) * slope p t u) * run B t u =
    t^j * run R t 0

theorem propagate {p A B R : Code} {j m b : ℕ} {x : ℝ}
    (h : ∀ t u, Regular p A B R j t u)
    (hx : 0 < x) (hx' : x ≤ 1) (hr : (bound R * x)^2 < (run R 0 0)^2)
    (hg : Grid p x m b) :
    ∀ t ∈ Ioc 0 x, ∀ u ∈ unit, 0 < run p t u := by
  have hp : 0 < margin p x := by
    obtain ⟨u,hu,he,_⟩ := margin_min p x
    rw [← he]
    exact grid_sound hg ⟨hx.le,hx'⟩ u hu
  have hc : Continuous (margin p) := isCompact_Icc.continuous_sInf (f := run p) (run_cont p)
  intro t ht u hu
  by_contra! hbad
  obtain ⟨v,hv,he,hm⟩ := margin_min p t
  have ht' : margin p t ≤ 0 := he.symm.trans_le ((hm hu).trans hbad)
  obtain ⟨s,hs,hs'⟩ := isPreconnected_Ioc.intermediate_value ht (right_mem_Ioc.mpr hx)
    hc.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨ht',hp.le⟩)
  obtain ⟨y,hy,hy',hm'⟩ := margin_min p s
  have hz : y * (1-y) * slope p s y = 0 := by
    rcases hy.1.eq_or_lt with hz|h₁
    · simp [← hz]
    rcases hy.2.eq_or_lt with hz|h₂
    · simp [hz]
    rw [(hm'.isLocalMin (Icc_mem_nhds h₁ h₂)).hasDerivAt_eq_zero (run_hasDeriv p s y),mul_zero]
  have hk := h s y
  rw [Regular,hy',hs',hz,zero_mul,zero_mul,add_zero] at hk
  have hzero := (mul_eq_zero.mp hk.symm).resolve_left (pow_ne_zero _ hs.1.ne')
  have hh := diff_bound R ⟨hs.1.le,hs.2.trans hx'⟩ (left_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    (δ := x) (by simp [abs_of_pos hs.1,hs.2]) (by simp [hx.le])
  rw [hzero,zero_sub,abs_neg] at hh
  exact not_le.mpr hr (sq_le_sq.mpr (hh.trans (le_abs_self _)))

end Plane.Isolates.Level
