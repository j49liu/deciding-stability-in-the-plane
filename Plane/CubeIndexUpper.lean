import Plane.CubeIndex

/-! # Upper bounds on the common domain of smooth field programs -/
noncomputable section
namespace Plane.Euler.Cube.Data
open Scalar Rates
open scoped ContDiff
variable {n e : ℕ} {X Y : V n → V n}

theorem Good.unique {s : Source n} {f g : V n → ℝ} (hf : Good s e f) (hg : Good s e g) :
    f = g := by
  funext x
  obtain ⟨R,hR⟩ := exists_nat_ge ‖x‖
  by_contra h
  have ha : 0 < |f x - g x| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨d,hd⟩ := exists_nat_gt (2 / |f x - g x|)
  have hd' : 0 < d := by exact_mod_cast ((show 0 < 2 / |f x - g x| by positivity).trans hd)
  obtain ⟨t,ht⟩ := hf.get R [] d hd'
  obtain ⟨⟨j,hj,hu⟩,hp⟩ := (hf.accept _ _ _ hd' t ht).2.2 x hR
  have h₁ : |Numeric.val t.2[j] - f x| ≤ (1:ℝ)/d := hp j hj hu.le
  have h₂ : |Numeric.val t.2[j] - g x| ≤ (1:ℝ)/d :=
    ((hg.accept _ _ _ hd' t ht).2.2 x hR).2 j hj hu.le
  have h₃ : (2:ℝ)/d < |f x - g x| := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ ha).mp hd
  rw [abs_sub_comm] at h₁
  apply h₃.not_ge
  exact (abs_sub_le _ (Numeric.val t.2[j]) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

theorem Accepts.unique (hx : Accepts e X) (hy : Accepts e Y) : X = Y := by
  funext x i
  exact congrFun ((hx.2.2 i).unique (hy.2.2 i)) x

def Domain (n e : ℕ) := ∃ X : V n → V n, Accepts e X

def Holds (P : (V n → V n) → Prop) (e : ℕ) := ∃ X, Accepts e X ∧ P X

theorem Accepts.holds (hx : Accepts e X) (P : (V n → V n) → Prop) : Holds P e ↔ P X := by
  constructor
  · rintro ⟨Y,hy,h⟩
    exact hy.unique hx ▸ h
  exact fun h => ⟨X,hx,h⟩

theorem index_upper (n : ℕ) :
    Upper PiThree (Domain n) (Holds (n := n) ODE.LS) ∧
    Upper SigmaThree (Domain n) (Holds (n := n) ODE.LAS) ∧
    Upper PiTwo (Domain n) (Holds (n := n) ODE.GAS) := by
  classical
  let F (k : ℕ) : V n → V n := if h : Domain n k then h.choose else 0
  have h (k : ℕ) (hk : Domain n k) : Accepts k (F k) := by
    unfold F
    rw [dite_eq_left hk]
    exact hk.choose_spec
  obtain ⟨⟨A,ha,hA⟩,⟨B,hb,hB⟩,⟨C,hc,hC⟩⟩ := upper (F := F) (s := decoder)
    (fun e he => (h e he).2.2) (fun e he => (h e he).2.1.of_le (by simp)) (fun e he => (h e he).1)
  exact ⟨⟨A,ha,fun e he => (hA e he).trans ((h e he).holds _).symm⟩,
    ⟨B,hb,fun e he => (hB e he).trans ((h e he).holds _).symm⟩,
    ⟨C,hc,fun e he => (hC e he).trans ((h e he).holds _).symm⟩⟩

end Plane.Euler.Cube.Data
