import Plane.ReturnFocus

/-!
# From a converging prediction stream to a score gap

The event stages are numbered from zero, with the represented integer
equal to stage plus one. The hypotheses on the penalty are the rounding
bound and attainment in the closure of the curve image. The location
and the width of the winning interval need not be known.
-/

noncomputable section
namespace Plane.Return.Focus
open Filter Set Topology Real

def Event (p : ℕ → Bool) (i : Bool) (j : ℕ) :=
  p j = i ∧ (j = 0 ∨ p (j-1) ≠ p j)

theorem last_event {p : ℕ → Bool} {i : Bool} (hp : ∀ᶠ j in atTop, p j = i) :
    ∃ m, Event p i m ∧ ∀ j, Event p (!i) j → j < m := by
  classical
  have h := eventually_atTop.mp hp
  let m := Nat.find h
  have he : ∀ j ≥ m, p j = i := Nat.find_spec h
  refine ⟨m,⟨he _ le_rfl,?_⟩,fun j hj => lt_of_not_ge fun hle => ?_⟩
  · rcases Nat.eq_zero_or_pos m with hm|hm
    · exact .inl hm
    · refine .inr fun hb => Nat.find_min h (show m-1 < m by omega) ?_
      intro j hj
      rcases le_or_gt m j with hh|hh
      · exact he _ hh
      · rw [show j = m-1 by omega,hb,he _ le_rfl]
  · have hh := (he j hle).symm.trans hj.1
    cases i <;> contradiction

def value (s : ℝ) := s / (1+s)

def score (S H : Bool → ℝ → ℝ) (i : Bool) (x : ℝ) :=
  value (S i x) - H i x

lemma value_lt {s t : ℝ} (hs : 0 ≤ s) (h : s < t) : value s < value t := by
  unfold value
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma value_le {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : value s ≤ value t :=
  h.eq_or_lt.elim (fun he => he ▸ le_rfl) (fun h => (value_lt hs h).le)

lemma value_lt_one {s : ℝ} (hs : 0 ≤ s) : value s < 1 := by
  rw [value,div_lt_one (by positivity)]
  linarith

structure Scores (p : ℕ → Bool) (S H : Bool → ℝ → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ S i x ∧ 0 ≤ H i x
  continuous : ∀ i, Continuous (score S H i)
  rounding : ∀ i x, H i x ≤ 1 → ∃ j, Event p i j ∧
    |S i x - π^2*((j:ℝ)+1)| ≤ 1/4
  witness : ∀ i j, Event p i j →
    (π^2*((j:ℝ)+1), (0:ℝ)) ∈ closure (range fun x => (S i x,H i x))

variable {p : ℕ → Bool} {S H : Bool → ℝ → ℝ} {i : Bool}

theorem Scores.le_one (h : Scores p S H) (i : Bool) (x : ℝ) : score S H i x ≤ 1 :=
  (sub_le_self _ (h.nonneg i x).2).trans (value_lt_one (h.nonneg i x).1).le

theorem Scores.gap (h : Scores p S H) (hp : ∀ᶠ j in atTop, p j = i) :
    ∃ a u c m : ℝ, u < a ∧ a < 1 ∧ 0 < c ∧ c ≤ 1 ∧
      (∀ x, |x-m| ≤ 3*c → a ≤ score S H i x) ∧ (∀ x, score S H (!i) x ≤ u) := by
  obtain ⟨k,hk,hk'⟩ := last_event hp
  let d := π^2*k + 1/4
  have hd : 0 ≤ d := by unfold d; positivity
  let y := π^2*((k:ℝ)+1)
  have hy : d < y := by unfold d y; nlinarith [pi_gt_three]
  obtain ⟨a,ha,ha'⟩ := exists_between (value_lt hd hy)
  let f (z : ℝ × ℝ) := value z.1 - z.2
  have hden : 1+y ≠ 0 := by linarith
  have hc : ContinuousAt f (y,0) :=
    (continuous_fst.continuousAt.div
      (continuous_const.add continuous_fst).continuousAt hden).sub continuous_snd.continuousAt
  have hf : a < f (y,0) := by simpa [f] using ha'
  obtain ⟨z,⟨x,rfl⟩,hx⟩ := ((mem_closure_iff_frequently.mp (h.witness i k hk)).and_eventually
    (hc.tendsto.eventually (lt_mem_nhds hf))).exists
  have hx' : a < score S H i x := hx
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp
    ((h.continuous i).continuousAt.tendsto.eventually (lt_mem_nhds hx'))
  refine ⟨a,value d,min (ε/4) 1,x,ha,ha'.trans (value_lt_one (hd.trans hy.le)),
    lt_min (by positivity) one_pos,min_le_right ..,fun t ht => ?_,fun t => ?_⟩
  · have htx : dist t x < ε := by
      rw [Real.dist_eq]
      linarith [min_le_left (ε/4) (1:ℝ)]
    exact le_of_lt (hδ htx)
  · obtain ⟨hs,hH⟩ := h.nonneg (!i) t
    by_cases hh : H (!i) t ≤ 1
    · obtain ⟨j,hj,hj'⟩ := h.rounding _ _ hh
      have hcast : (j:ℝ) + 1 ≤ k := by exact_mod_cast (show j+1 ≤ k from hk' j hj)
      have hsd : S (!i) t ≤ d := by
        unfold d
        linarith [(abs_le.mp hj').2,mul_le_mul_of_nonneg_left hcast (sq_nonneg π)]
      exact (sub_le_self _ hH).trans (value_le hs hsd)
    · have hu : 0 ≤ value d := by unfold value; positivity
      unfold score
      linarith [value_lt_one hs]

theorem Scores.strict (h : Scores p S H) (hp : ∀ᶠ j in atTop, p j = i) :
    ∀ᶠ T in atTop, ∀ σ U, Turn (score S H i) (score S H (!i)) σ T U →
      σ*T < σ*U (2*π) := by
  obtain ⟨a,u,c,m,ha,ha',hc,hc',hw,hl⟩ := h.gap hp
  exact strict_turn (h.le_one i) ha ha' hc hc' hw hl

/-- With the score hypotheses and a return section for the radial
equation, attraction and stability both recover the limiting bit. -/
theorem Scores.outcome {E : Type*} [NormedAddCommGroup E] {f : Evolution E}
    {P : ℝ → ℝ} {r : ℝ} (h : Scores p S H) (hp : ∀ᶠ j in atTop, p j = i)
    (s : Section f P r)
    (ht : Near fun x => ∃ U, Turn (score S H i) (score S H (!i))
      (if i then 1 else -1) (1/x^2) U ∧ U (2*π) = 1/(P x)^2) :
    (f.LS ↔ i = true) ∧ (f.LAS ↔ i = true) := by
  have he := focus_sign s.germ ((h.strict hp).mono (fun _ ht => ht _)) ht
  rw [s.ls_iff,s.las_iff,he.1,he.2]
  cases i <;> norm_num

end Plane.Return.Focus
