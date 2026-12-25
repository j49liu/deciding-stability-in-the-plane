import Plane.EulerLocal

/-!
# Certified Euler meshes

The error induction proves existence of the exact solution simultaneously.
A mesh may use a local defect of size δ² and needs field evaluations only
at nodes inside the test ball. The same induction gives soundness and
capture, with different justifications of the bound on each node.
-/

namespace Plane.Euler
open Set

variable {M H L : ℕ} {δ : ℝ}

noncomputable def cost (M : ℕ) (δ : ℝ) (n : ℕ) :=
  (1 + M*δ)^n * (δ + n * δ^2 * (1 + (M:ℝ)^2))

theorem cost_step (M n : ℕ) (hd : 0 < δ) :
    (1 + M*δ) * cost M δ n + δ^2 * (1 + (M:ℝ)^2) ≤ cost M δ (n+1) := by
  have ho : 1 ≤ 1 + M*δ := le_add_of_nonneg_right (by positivity)
  have hh := le_mul_of_one_le_left (show 0 ≤ δ^2 * (1 + (M:ℝ)^2) by positivity)
    (one_le_pow₀ ho (n := n+1))
  unfold cost
  rw [Nat.cast_succ,pow_succ (1+M*δ)]
  rw [pow_succ (1+M*δ)] at hh
  linarith only [hh]

theorem cost_le (hd : 0 < δ) (ht : (L:ℝ)*δ ≤ H) :
    cost M δ L ≤ δ * B M H := by
  have hp : (1 + M*δ)^L ≤ (3:ℝ)^(M*H) := by
    calc
      _ ≤ Real.exp (M*δ)^L := pow_le_pow_left₀ (by positivity)
        (by simpa [add_comm] using Real.add_one_le_exp (M*δ)) _
      _ ≤ Real.exp 1 ^ (M*H) := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul]
        linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) M)]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hq : δ + L * δ^2 * (1 + (M:ℝ)^2) ≤ δ * (1 + H * (1 + (M:ℝ)^2)) := by
    linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ δ * (1 + (M:ℝ)^2) by positivity)]
  refine (mul_le_mul hp hq (by positivity) (by positivity)).trans_eq ?_
  unfold B
  push_cast
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : Evolution E} {F : E → E} {R : ℕ} {z : ℕ → E} {x : E}

theorem estimate (hf : Traces f F) (hb : Bounds F R M) (hs : Steps F R δ z L)
    (hd : Small M H δ) (ht : (L:ℝ)*δ ≤ H) (hx : ‖x - z 0‖ ≤ δ)
    (hz : ∀ n ≤ L, f.live x (n*δ) → ‖f.run x (n*δ) - z n‖ ≤ 1/4 → ‖z n‖ ≤ R) :
    ∀ n ≤ L, f.live x (n*δ) ∧ ‖f.run x (n*δ) - z n‖ ≤ cost M δ n ∧ ‖z n‖ ≤ R := by
  have hδ := hd.pos
  have bound (n : ℕ) (hn : n ≤ L) : cost M δ n ≤ 1/4 :=
    (cost_le hδ ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hδ.le).trans ht)).trans hd.error
  intro n hn
  induction n with
  | zero =>
    have hl : f.live x ((0:ℕ)*δ) := by simpa using f.initial x
    have he : ‖f.run x ((0:ℕ)*δ) - z 0‖ ≤ cost M δ 0 := by simpa [cost,f.start]
    exact ⟨hl,he,hz _ hn hl (he.trans (bound _ hn))⟩
  | succ n ih =>
    have hn' := Nat.le_of_succ_le hn
    obtain ⟨hl,he,hz'⟩ := ih hn'
    obtain ⟨hl',hr⟩ := step hf hb hd hz' (he.trans (bound _ hn')) (hs _ hn hz')
    have htime : 0 ≤ (n:ℝ)*δ := by positivity
    have hl'' : f.live x ((n:ℝ)*δ+δ) := (f.existence _ _ _ htime hδ.le).mpr ⟨hl,hl'⟩
    have hal : f.live x (((n+1:ℕ):ℝ)*δ) := by
      rwa [Nat.cast_succ,add_mul,one_mul]
    have heu : ‖f.run x (((n+1:ℕ):ℝ)*δ) - z (n+1)‖ ≤ cost M δ (n+1) := by
      rw [Nat.cast_succ,add_mul,one_mul,f.evolve _ _ _ htime hδ.le hl'']
      exact hr.trans ((add_le_add_left (mul_le_mul_of_nonneg_left he (by positivity)) _).trans
        (cost_step M n hδ))
    exact ⟨hal,heu,hz _ hn hal (heu.trans (bound _ hn))⟩

theorem sound (hf : Traces f F) (hb : Bounds F R M) (hs : Steps F R δ z L)
    (hd : Small M H δ) (ht : (L:ℝ)*δ ≤ H) (hx : ‖x - z 0‖ ≤ δ)
    (hz : ∀ n ≤ L, ‖z n‖ ≤ R) :
    f.live x (L*δ) ∧ ‖f.run x (L*δ) - z L‖ ≤ δ * B M H := by
  obtain ⟨hl,he,_⟩ := estimate hf hb hs hd ht hx (fun n hn _ _ => hz n hn) L le_rfl
  exact ⟨hl,he.trans (cost_le hd.pos ht)⟩

theorem capture (hf : Traces f F) (hb : Bounds F R M) (hs : Steps F R δ z L)
    (hd : Small M H δ) (ht : (L:ℝ)*δ ≤ H) (hx : ‖x - z 0‖ ≤ δ)
    (hl : ∀ t ∈ Icc 0 ((L:ℝ)*δ), f.live x t ∧ ‖f.run x t‖ + 1 ≤ R) :
    ∀ n ≤ L, ‖z n‖ ≤ R := by
  have hδ := hd.pos
  have hz (n : ℕ) (hn : n ≤ L) (_ : f.live x (n*δ))
      (he : ‖f.run x (n*δ) - z n‖ ≤ 1/4) : ‖z n‖ ≤ R := by
    have hmem : (n:ℝ)*δ ∈ Icc (0:ℝ) (L*δ) :=
      ⟨by positivity,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hδ.le⟩
    linarith [norm_le_norm_add_norm_sub (f.run x (n*δ)) (z n),(hl _ hmem).2]
  exact fun n hn => (estimate hf hb hs hd ht hx hz n hn).2.2

end Plane.Euler
