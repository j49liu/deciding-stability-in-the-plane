import Plane.ChainZero
import Plane.ChainIdealBasis

/-! # Correctness of the finite differential ideal test -/
noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology

theorem diff_linear (v : ℕ → ℝ) (p : Poly) (e s : ℕ) :
    value v (diff (along e s) p) =
      (1-(s:ℝ)) * value v (diff (along e 0) p) + (s:ℝ) * value v (diff (along e 1) p) := by
  have hw (w : Word) : value v (termDiff (along e s) w) =
      (1-(s:ℝ)) * value v (termDiff (along e 0) w) +
      (s:ℝ) * value v (termDiff (along e 1) w) := by
    induction w with
    | nil => simp [termDiff,value]
    | cons i w ih =>
      rw [termDiff_cons,termDiff_cons,termDiff_cons,ih]
      simp only [along_eq,Nat.cast_zero,Nat.cast_one]
      ring
  induction p with
  | nil => simp [diff,value]
  | cons w p ih =>
    change value v (termDiff (along e s) w ++ diff (along e s) p) = _
    rw [value_append,ih,hw]
    simp only [diff,List.flatMap_cons,value_append]
    ring

variable {e n : ℕ} {v : ℕ → Pt → ℝ} {p q : Poly} {B : List Poly}

theorem Vanishes.witness (hp : Vanishes v p) (h : System e v) : Witness e p := by
  obtain ⟨B,hp',hv,hs⟩ := basis e (Vanishes v) p hp
  exact ⟨B,fun q hq => ⟨(hv q hq).init h,hs _ ((hv q hq).diff h 0),
    hs _ ((hv q hq).diff h 1)⟩,hp'⟩


theorem combo_zero (h : System e v) {s : ℕ} (C : List Poly)
    (hz : ∀ q ∈ B, ∀ i ≤ n, iteratedDeriv i (line v s q) 0 = 0) :
    iteratedDeriv n (line v s (combo B C)) 0 = 0 := by
  induction B generalizing C with
  | nil => exact zero_line n
  | cons b B ih =>
    cases C with
    | nil => exact zero_line n
    | cons c C =>
      have he : line v s (combo (b::B) (c::C)) =
          line v s b * line v s c + line v s (combo B C) := by
        funext x
        change value _ (times b c ++ combo B C) = _
        rw [value_append,times_value]; rfl
      have hb := h.line_analytic s b
      have hc := h.line_analytic s c
      rw [he,iteratedDeriv_add (hb.mul hc).contDiffAt (h.line_analytic _ _).contDiffAt,
        ih C (fun q hq => hz q (List.mem_cons_of_mem _ hq)),add_zero,
        iteratedDeriv_mul hb.contDiffAt hc.contDiffAt]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hz b List.mem_cons_self i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_zero,zero_mul]

theorem Span.zero (hp : Span e B p) (h : System e v) {s : ℕ}
    (hz : ∀ q ∈ B, ∀ i ≤ n, iteratedDeriv i (line v s q) 0 = 0) :
    iteratedDeriv n (line v s p) 0 = 0 := by
  obtain ⟨C,he⟩ := hp
  have he' : line v s p =ᶠ[𝓝 0] line v s (combo B C) := (h.equal he).comp_tendsto (ray_tends s)
  rw [he'.iteratedDeriv_eq n]
  exact combo_zero h C hz


theorem Closed.zero (hb : Closed e B) (h : System e v) (s n : ℕ) :
    ∀ q ∈ B, iteratedDeriv n (line v s q) 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq
    obtain ⟨hi,hx,hy⟩ := hb q hq
    cases n with
    | zero =>
      rw [on_line h]
      exact hi
    | succ n =>
      have hz : ∀ b ∈ B, ∀ i ≤ n, iteratedDeriv i (line v s b) 0 = 0 :=
        fun b h' i hi => ih i (by omega) b h'
      let X := line v s (diff (along e 0) q)
      let Y := line v s (diff (along e 1) q)
      have he : deriv (line v s q) =ᶠ[𝓝 0]
          fun t => (1-(s:ℝ)) * X t + (s:ℝ) * Y t := by
        filter_upwards [value_deriv (h.on_ray s) q] with t ht
        exact ht.deriv.trans (diff_linear _ _ _ _)
      have ha : AnalyticAt ℝ X 0 := h.line_analytic _ _
      have hd : AnalyticAt ℝ Y 0 := h.line_analytic _ _
      have hX : AnalyticAt ℝ (fun t => (1-(s:ℝ))*X t) 0 := analyticAt_const.mul ha
      have hY : AnalyticAt ℝ (fun t => (s:ℝ)*Y t) 0 := analyticAt_const.mul hd
      rw [iteratedDeriv_succ',he.iteratedDeriv_eq n,iteratedDeriv_fun_add
        hX.contDiffAt hY.contDiffAt,
        iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
      change (1-(s:ℝ)) * iteratedDeriv n (line v s (diff (along e 0) q)) 0 +
        (s:ℝ) * iteratedDeriv n (line v s (diff (along e 1) q)) 0 = 0
      rw [hx.zero h hz,hy.zero h hz,mul_zero,mul_zero,add_zero]

theorem witness_iff (h : System e v) : Witness e p ↔ Vanishes v p := by
  refine ⟨?_,fun hp => hp.witness h⟩
  rintro ⟨B,hb,hp⟩
  exact (vanishes_iff h).mpr fun s n => hb.zero h s n p hp

end Plane.Chain
