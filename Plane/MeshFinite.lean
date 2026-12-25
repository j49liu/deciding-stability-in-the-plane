import Plane.MeshTests

/-! # Uniform margins and sufficiently fine rational meshes -/
namespace Plane.Euler
open Set Metric
variable {E : Type} [NormedAddCommGroup E] {f : Evolution E}

theorem cylinder {K : Set E} (hc : IsCompact K) {T : ℝ} (h : ∀ x ∈ K, f.live x T) :
    ∃ R : ℕ, ∀ x ∈ K, ∀ t ∈ Icc 0 T, f.live x t ∧ ‖f.run x t‖ + 1 ≤ R := by
  have hs : K ×ˢ Icc (0:ℝ) T ⊆ {p : E × ℝ | f.live p.1 p.2} :=
    fun p hp => Evolution.live_mono (h _ hp.1) hp.2
  obtain ⟨r,hr⟩ := (hc.prod isCompact_Icc).bddAbove_image (f.continuous.norm.mono hs)
  obtain ⟨R,hR⟩ := exists_nat_gt (r+1)
  refine ⟨R,fun x hx t ht => ⟨Evolution.live_mono (h _ hx) ht,?_⟩⟩
  have hrt : ‖f.run x t‖ ≤ r := hr ⟨(x,t),⟨hx,ht⟩,rfl⟩
  linarith

theorem margin [ProperSpace E] {a b T : ℝ} (ha : 0 ≤ a) (h : f.Enters a b T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : E, ‖x‖ ≤ a → ‖f.run x T‖ + 2*ε < b := by
  have hc : ContinuousOn (fun x : E => ‖f.run x T‖) (closedBall 0 a) :=
    f.continuous.norm.comp (continuous_id.prodMk (continuous_const (y := T))).continuousOn
      (fun x hx => (h x (mem_closedBall_zero_iff.mp hx)).1)
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:E) a).exists_isMaxOn
    ⟨0,mem_closedBall_self ha⟩ hc
  have hb := (h z (mem_closedBall_zero_iff.mp hz)).2
  refine ⟨(b-‖f.run z T‖)/3,by linarith,fun x hx => ?_⟩
  have : ‖f.run x T‖ ≤ ‖f.run z T‖ := hm (mem_closedBall_zero_iff.mpr hx)
  linarith

theorem fine (M H u : ℕ) (hu : 0 < u) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < u*n ∧ 4*M ≤ u*n ∧ 4*B M H ≤ u*n ∧ (B M H:ℝ)/(u*n:ℕ) < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((B M H:ℝ)/ε)
  let v := n+4*M+4*B M H+1
  have hv : v ≤ u*v := Nat.le_mul_of_pos_left _ hu
  refine ⟨v,by omega,by omega,by omega,?_⟩
  have hn' : (n:ℝ) ≤ ((u*v:ℕ):ℝ) := by exact_mod_cast (show n ≤ u*v by omega)
  have hd : 0 < u*v := by omega
  rw [div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ he]
  exact hn.trans_le hn'

theorem refine_time {q : ℚ} (hq : (0:ℝ) ≤ q) (M H : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d L : ℕ, 0 < d ∧ 4*M ≤ d ∧ 4*B M H ≤ d ∧ (B M H:ℝ)/d < ε ∧
      (L:ℝ)*(1/d) = q := by
  obtain ⟨n,hd,hM,hB,hε⟩ := fine M H q.den q.den_pos he
  refine ⟨q.den*n,q.num.toNat*n,hd,hM,hB,hε,?_⟩
  have h0 : 0 ≤ q := by exact_mod_cast hq
  have hp : 0 < n := Nat.pos_of_ne_zero (by intro hn; simp [hn] at hd)
  have hq' : (q.num.toNat:ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)
  rw [Rat.cast_def,Nat.cast_mul,Nat.cast_mul,hq']
  have := q.den_pos
  field_simp

theorem small_mesh {d M H : ℕ} (hd : 0 < d) (hm : 4*M ≤ d) (hb : 4*B M H ≤ d) :
    Small M H (1/(d:ℝ)) := by
  have h : (0:ℝ) < d := by positivity
  have h₁ : 4*(M:ℝ) ≤ d := by exact_mod_cast hm
  have h₂ : 4*(B M H:ℝ) ≤ d := by exact_mod_cast hb
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

end Plane.Euler
