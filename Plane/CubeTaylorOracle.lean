import Plane.CubeTaylorCheck

/-! # Finite-time routines from exact Taylor data in every dimension n + 2 -/
noncomputable section
namespace Plane.Pad.Power
open Euler

variable {n e R d i j N : ℕ} {l : List ℕ} {p : Program n}
  {A : Multi n → Space n} {F : Space n → Space n} {V : Args → ℕ}

def oracle (p : Program n) (hv : Primrec V) : Net.Oracle where
  bound := cap p
  value := sample p V
  bound_re := cap_re p
  value_re := sample_re p hv

theorem ExactName.cert (h : ExactName p e A F) (R d : ℕ) (hd : 0 < d) :
    ∃ N l, Cert p e R d N l := by
  obtain ⟨N,hN⟩ := h.stop R d hd
  have hv (k : ℕ) : ∃ v, p.coeff e (enumerate n k) (stored n v) := by
    obtain ⟨v,hv⟩ := h.get (enumerate n k)
    obtain ⟨u,hu⟩ := store v
    exact ⟨u,hu.symm ▸ hv⟩
  choose f hf using hv
  refine ⟨N,(List.range (cut n N)).map f,hN,fun k hk => ?_⟩
  simpa only [use,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hk,
    Option.map_some,Option.getD_some] using hf k

theorem ExactName.cap (h : ExactName p e A F) (R : ℕ) :
    (∃ M, Power.cap p e R M) ∧ ∀ M, Power.cap p e R M → Bounds F R M := by
  constructor
  · obtain ⟨N,l,hc⟩ := h.cert (2*(R+1)) 1 one_pos
    obtain ⟨b,hb⟩ := ((Set.finite_Iio (cut n N)).image (weight A (2*(R+1)))).bddAbove
    obtain ⟨m,hm⟩ := exists_nat_gt b
    refine ⟨_,(m,N,l),hc,fun k hk => ?_,rfl⟩
    unfold small
    rw [h.exactCoeff _ _ (hc.2 k hk),lt_div_iff₀' (by positivity)]
    exact (hb ⟨k,hk,rfl⟩).trans_lt hm
  rintro _ ⟨⟨m,N,l⟩,hc,hs,rfl⟩
  apply h.bounds (h.tail _ _ one_pos _ hc.1)
  intro k hk
  have he := hs k hk
  unfold small at he
  rw [h.exactCoeff _ _ (hc.2 k hk),lt_div_iff₀' (by positivity)] at he
  exact he.le

theorem ExactName.locallyLipschitz (h : ExactName p e A F) : LocallyLipschitz F := by
  intro x
  obtain ⟨R,hR⟩ := exists_nat_gt ‖x‖
  obtain ⟨⟨M,hM⟩,ht⟩ := h.cap R
  refine ⟨M,Metric.closedBall 0 ((R:ℝ)+1),Metric.closedBall_mem_nhds_of_mem
    (mem_ball_zero_iff.mpr (by linarith)),lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro y hy z hz
  rw [NNReal.coe_natCast]
  exact (ht _ hM).lip _ _ (mem_closedBall_zero_iff.mp hy) (mem_closedBall_zero_iff.mp hz)

theorem ExactName.sample (h : ExactName p e A F)
    (he : ∀ q, point n (V q) = total n q) (hd : 0 < d) (i : ℕ) :
    (∃ j, Power.sample p V e d i j) ∧
      ∀ j, Power.sample p V e d i j → ‖point n j - F (point n i)‖ ≤ (1:ℝ)/d := by
  constructor
  · obtain ⟨R,hR⟩ := exists_nat_gt ‖point n i‖
    obtain ⟨N,l,hc⟩ := h.cert R d hd
    exact ⟨_,(R,N,l),hR,hc,rfl⟩
  rintro _ ⟨⟨R,N,l⟩,hR,hc,rfl⟩
  have hs : total n (i,cut n N,l) =
      ∑ k ∈ Finset.range (cut n N), term A (point n i) k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [term,h.exactCoeff _ _ (hc.2 k (Finset.mem_range.mp hk))]
  rw [he,hs]
  exact h.estimate (h.tail _ _ hd _ hc.1) hd hR.le

theorem ExactName.valid (h : ExactName p e A F) (hv : Primrec V)
    (he : ∀ q, point n (V q) = total n q) :
    Valid (grid n) (Cube.routines (n+2) (oracle p hv)) e F := by
  refine ⟨fun R => (h.cap R).1,fun R => (h.cap R).2,?_,?_⟩
  · intro d hd i
    obtain ⟨k,hk⟩ := (h.sample he hd i).1
    exact ⟨_,k,hk,rfl⟩
  rintro d hd i _ ⟨k,hk,rfl⟩
  change ‖point n (Cube.update (n+2) d i k) - (point n i + ((1:ℝ)/d) • F (point n i))‖ ≤ _
  rw [update_point,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg
    (by positivity),sq]
  exact mul_le_mul_of_nonneg_left ((h.sample he hd i).2 k hk) (by positivity)

end Plane.Pad.Power
