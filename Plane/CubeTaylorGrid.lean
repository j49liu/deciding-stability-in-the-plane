import Plane.CubeTaylorIndex

/-! # Expressing the rational cube grid in product coordinates -/
noncomputable section
namespace Plane.Pad.Power
open Euler
variable {n : ℕ}

abbrev Space (n : ℕ) := Net.Pt × Extra n

def vec {α : Type} (x y : α) (w : Fin n → α) : Fin (n+2) → α :=
  Fin.cons x (Fin.cons y w)

theorem vec_pr {α β : Type} [Primcodable α] [Primcodable β]
    {f g : α → β} {h : α → Fin n → β} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => vec (f a) (g a) (h a)) := cons_pr hf (cons_pr hg hh)

def sep (n : ℕ) : Cube.V (n+2) ≃ₗᵢ[ℝ] Space n where
  toFun x := (![x 0,x 1],fun i => x i.succ.succ)
  invFun x := vec (x.1 0) (x.1 1) x.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    simp [vec]
  right_inv x := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    funext i
    simp [vec]
  map_add' x y := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    rfl
  map_smul' c x := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    rfl
  norm_map' x := by
    change ‖(![x 0,x 1],fun i : Fin n => x i.succ.succ)‖ = ‖x‖
    rw [Prod.norm_def,Net.norm_point]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    apply le_antisymm
    · exact max_le (max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => norm_le_pi_norm x i.succ.succ))
    apply (pi_norm_le_iff_of_nonneg (le_max_of_le_right (norm_nonneg _))).mpr
    intro i
    refine Fin.cases (le_max_of_le_left (le_max_left _ _)) (fun j => ?_) i
    refine Fin.cases (le_max_of_le_left (le_max_right _ _)) (fun k => ?_) j
    exact le_max_of_le_right (norm_le_pi_norm (fun i : Fin n => x i.succ.succ) k)

def point (n i : ℕ) := sep n (Cube.pt (n+2) i)

@[simp] theorem point_norm (n i : ℕ) : ‖point n i‖ = ‖Cube.pt (n+2) i‖ := (sep n).norm_map _

def grid (n : ℕ) : Grid (Space n) where
  pt := point n
  dense := (sep n).surjective.denseRange.comp (Cube.dense _) (sep n).continuous
  count := Cube.count (n+2)
  net := Cube.net (n+2)
  count_pr := Cube.count_pr _
  net_pr := Cube.net_pr _
  inside a b d hb hd j hj := by rw [point_norm]; exact Cube.inside _ a b d hb hd j hj
  cover a b d hb hd x hx := by
    obtain ⟨y,rfl⟩ := (sep n).surjective x
    rw [LinearIsometryEquiv.norm_map] at hx
    obtain ⟨j,hj,h⟩ := Cube.cover _ a b d hb hd y hx
    exact ⟨j,hj,by rw [point,← map_sub,LinearIsometryEquiv.norm_map]; exact h⟩
  near := by simp only [point_norm]; exact (Cube.near_pr _).computablePred.to_re
  far := by simp only [point_norm]; exact (Cube.far_pr _).computablePred.to_re

theorem update_point (n d i j : ℕ) :
    point n (Cube.update (n+2) d i j) = point n i + ((1:ℝ)/d) • point n j := by
  simp only [point,Cube.update_pt,map_add,map_smul]

def multiVec (k : Multi n) := vec k.1.1 k.1.2 k.2

theorem multiVec_pr (n : ℕ) : Primrec (multiVec (n := n)) :=
  vec_pr (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd

theorem degree_vec (k : Multi n) : degree k = ∑ i, multiVec k i := by
  simp [degree,multiVec,vec,Fin.sum_univ_succ,add_assoc]

theorem mono_vec (x : Space n) (k : Multi n) :
    monomial x k = ∏ i, (sep n).symm x i ^ multiVec k i := by
  change _ = ∏ i, vec (x.1 0) (x.1 1) x.2 i ^ multiVec k i
  simp [monomial,multiVec,vec,Fin.prod_univ_succ,mul_assoc]

end Plane.Pad.Power
