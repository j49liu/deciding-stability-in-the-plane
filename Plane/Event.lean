import Plane.EventScores
import Plane.ReturnEvents

/-!
# Event scores for a uniform family of prediction streams

For each bit, only enumerability of its event relation is required.
Convergence of the prediction stream is used later, when extracting
a strict score gap from the final event.
-/

noncomputable section
namespace Plane.Return.Focus
open Scalar Scalar.Penalty Real Set Plane.Score Plane.Return.Focus.Lattice

theorem one_bit {U : ℕ → ℕ → Prop} (hU : Enumerable U) :
    ∃ S H : ℕ → ℝ → ℝ,
      Sine (fun e (z : Fin 2 → ℝ) => S e (z 0)) ∧
      Sine (fun e (z : Fin 2 → ℝ) => H e (z 0)) ∧
      (∀ e x, 0 ≤ S e x ∧ 0 ≤ H e x) ∧
      (∀ e x, H e x ≤ 1 → ∃ j, U e j ∧ |S e x - π^2*((j:ℝ)+1)| ≤ 1/4) ∧
      ∀ e j, U e j → (π^2*((j:ℝ)+1),(0:ℝ)) ∈ closure (range fun x => (S e x,H e x)) := by
  obtain ⟨m,_,P,hp⟩ := OAI.SingleFold.main 2 (by decide) {a | U (a 0) (a 1)} hU.vector
  have he (e j : ℕ) : U e j ↔ ∃ w, penaltyEval P e j w = 0 := (hp ![e,j]).1
  obtain ⟨a,F,hF,_,hf⟩ := residual_exists P
  obtain ⟨K,d,C,L,hc,hl,hK,hK',h₁,h₂⟩ := common_weight hF
  let g (z : Fin 2 → ℝ) := path (m := m) (z 0)
  have hz : g 0 = 0 := by funext i; simp [g,path,Scalar.harmonic]
  refine ⟨fun _ x => marker (path (m := m) x),fun e x => penalty K d F e (path x),
    marker_sine g path_sine,penalty_sine hF K d g path_sine hz,
    fun _ _ => ⟨marker_nonneg _,penalty_nonneg⟩,?_,?_⟩
  · intro e x hx
    obtain ⟨k,hk,hd⟩ := Lattice.round hc hl hK hK' h₁ h₂ hx
    rw [hf] at hk
    exact ⟨k none,(he e _).mpr ⟨fun i => k (some i),int_gap a hk⟩,hd⟩
  · intro e j hj
    obtain ⟨w,hw⟩ := (he e j).mp hj
    refine target hF K d e (k := code j w) ?_
    rw [hf,show residual P e (code j w) = 0 from hw,Int.cast_zero,mul_zero]

theorem continuous_eval {f : ℕ → ℝ → ℝ}
    (h : Sine (fun e (z : Fin 2 → ℝ) => f e (z 0))) (e : ℕ) : Continuous (f e) := by
  have hc := continuousOn_univ.mp (h.analytic e).continuousOn
  exact hc.comp (show Continuous (fun x : ℝ => fun _ : Fin 2 => x) by fun_prop)

theorem event_scores {p : ℕ → ℕ → Bool}
    (hp : ∀ i, Enumerable (fun e j => Event (p e) i j)) :
    ∃ S H : ℕ → Bool → ℝ → ℝ,
      (∀ i, Sine (fun e (z : Fin 2 → ℝ) => S e i (z 0))) ∧
      (∀ i, Sine (fun e (z : Fin 2 → ℝ) => H e i (z 0))) ∧
      ∀ e, Scores (p e) (S e) (H e) := by
  choose S H hs hh hn hr hw using fun i => one_bit (hp i)
  refine ⟨fun e i => S i e,fun e i => H i e,hs,hh,fun e =>
    ⟨fun i => hn i e,?_,fun i => hr i e,fun i => hw i e⟩⟩
  intro i
  have hc := continuous_eval (hs i) e
  have hd : Continuous (fun x => 1 + S i e x) := continuous_const.add hc
  exact (hc.div hd (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (hn i e x).1).ne')).sub
    (continuous_eval (hh i) e)

end Plane.Return.Focus
