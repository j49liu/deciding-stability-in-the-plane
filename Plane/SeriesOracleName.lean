import Plane.SeriesOracleFold

/-!
# A partial name for entire planar fields

The two graphs concern single coefficients and the absolute tail.
Neither graph describes solutions or derivatives. Coefficient calls may
supply rational approximations, so an exact rational name also works.
Only the designated field indices carry termination and accuracy promises.
-/

noncomputable section
namespace Plane.Euler.Net.Series
open Finset Filter

structure Program where
  coeff : ℕ → ℕ → ℕ → ℕ → Prop
  cutoff : ℕ → ℕ → ℕ → ℕ → Prop
  coeff_re : REPred (fun z : ℕ × ℕ × ℕ × ℕ => coeff z.1 z.2.1 z.2.2.1 z.2.2.2)
  cutoff_re : REPred (fun z : ℕ × ℕ × ℕ × ℕ => cutoff z.1 z.2.1 z.2.2.1 z.2.2.2)

structure Names (p : Program) (e : ℕ) (a : ℕ → Pt) (F : Pt → Pt) : Prop where
  represents : Represents a F
  get : ∀ k d, 0 < d → ∃ j, p.coeff e k d j
  accurate : ∀ k d, 0 < d → ∀ j, p.coeff e k d j → ‖pt j - a k‖ ≤ (1:ℝ)/d
  stop : ∀ R d, 0 < d → ∃ N, p.cutoff e R d N
  tail : ∀ R d, 0 < d → ∀ N, p.cutoff e R d N → Tail a R d N

def Cert (p : Program) (e R d N : ℕ) (c : List ℕ) :=
  p.cutoff e R d N ∧ ∀ k < N, p.coeff e k (precision R d N k) (c.getD k 0)

variable {p : Program} {e R d N : ℕ} {a : ℕ → Pt} {F : Pt → Pt} {c : List ℕ}

theorem Names.cert (h : Names p e a F) (R d : ℕ) (hd : 0 < d) :
    ∃ N c, Cert p e R d N c := by
  obtain ⟨n,hn⟩ := h.stop R d hd
  choose f hf using fun k => h.get k _ (precision_pos hd R n k)
  refine ⟨n,(List.range n).map f,hn,fun k hk => ?_⟩
  have ht : k < ((List.range n).map f).length := by simpa using hk
  simpa only [List.getD,List.getElem?_eq_getElem ht,Option.getD_some,
    List.getElem_map,List.getElem_range] using hf k

theorem Names.cap (h : Names p e a F) (hc : Cert p e R 1 N c) :
    ∀ᶠ m in atTop, ∑ k ∈ range m, weight a R k ≤ (Series.cap (R,N,c) : ℝ) := by
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [← sum_range_add_sum_Ico _ hm,Series.cap,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  apply add_le_add
  · apply sum_le_sum
    intro k hk
    have hd := precision_pos one_pos R N k
    have ha := (h.accurate k _ hd _ (hc.2 k (mem_range.mp hk))).trans
      (one_div_le_one_div_of_le zero_lt_one
        (show (1:ℝ) ≤ precision R 1 N k by exact_mod_cast hd))
    rw [one_div_one,norm_sub_rev] at ha
    have hb : ‖a k‖ ≤ ‖pt (c.getD k 0)‖ + 1 := by
      rw [add_comm,← sub_le_iff_le_add]
      exact (norm_sub_norm_le _ _).trans ha
    rw [weight,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (hb.trans (size_bound (c.getD k 0))) (by positivity)
  · simpa using h.tail R 1 one_pos N hc.1 m hm

private theorem term_error (h : Names p e a F) (hc : Cert p e R d N c)
    (hd : 0 < d) {x : Pt} (hx : ‖x‖ ≤ R) {k : ℕ} (hk : k < N) :
    ‖term (sample c) x k - term a x k‖ ≤ 1 / (((N:ℝ)+1)*d) := by
  have he := h.accurate k _ (precision_pos hd R N k) _ (hc.2 k hk)
  have hm := abs_mono k (hx.trans (le_add_of_nonneg_right zero_le_one))
  rw [term,term,← smul_sub,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul hm he (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold precision
  push_cast
  field_simp

theorem Names.approx (h : Names p e a F) (hc : Cert p e R d N c)
    (hd : 0 < d) {i : ℕ} (hi : ‖pt i‖ ≤ R) :
    ‖partialValue (i,N,c) - F (pt i)‖ ≤ (1:ℝ)/d + 1/d := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ k ∈ range N, term a (pt i) k) _).trans
    (add_le_add ?_ (approximate h.represents (h.tail _ _ hd _ hc.1) hi))
  rw [partialValue,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun k hk =>
    term_error h hc hd hi (mem_range.mp hk))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp
  linarith

end Plane.Euler.Net.Series
