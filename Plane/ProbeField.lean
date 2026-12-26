import Plane.ProbeFlowDefs

/-! # Effective local evaluation of the vector field -/

namespace Plane.Euler.Net

def FieldProbe (o : Oracle) (e i j w d : ℕ) : Prop :=
  ∃ R M : ℕ, o.bound e R M ∧ 0 < d ∧ 0 < w ∧ w*(M+1) ≤ d ∧
    ‖pt i‖ < R ∧ o.value e d i j

theorem fieldProbe_re (o : Oracle) {α : Type} [Primcodable α] {e i j w d : α → ℕ}
    (he : Primrec e) (hi : Primrec i) (hj : Primrec j) (hw : Primrec w) (hd : Primrec d) :
    REPred (fun a => FieldProbe o (e a) (i a) (j a) (w a) (d a)) := by
  let P (a : α) (u : ℕ × ℕ) :=
    o.bound (e a) u.1 u.2 ∧ 0 < d a ∧ 0 < w a ∧ w a*(u.2+1) ≤ d a ∧
    ‖pt (i a)‖ < u.1 ∧ o.value (e a) (d a) (i a) (j a)
  apply (enum_exists (P := P) ?_).of_eq
  · intro a
    simp only [P,FieldProbe,Prod.exists]
  have hx := Primrec.fst (α := α) (β := ℕ × ℕ)
  have hy := Primrec.snd (α := α) (β := ℕ × ℕ)
  have hR := Primrec.fst.comp hy
  have hM := Primrec.snd.comp hy
  have hd' := hd.comp hx
  have hw' := hw.comp hx
  refine both (Euler.pre o.bound_re ((he.comp hx).pair hy)) ?_
  refine both (Primrec.nat_lt.comp (.const 0) hd').computablePred.to_re ?_
  refine both (Primrec.nat_lt.comp (.const 0) hw').computablePred.to_re ?_
  refine both (Primrec.nat_le.comp (Primrec.nat_mul.comp hw'
    (Primrec.succ.comp hM)) hd').computablePred.to_re ?_
  refine both ?_ (Euler.pre o.value_re ((he.comp hx).pair
    (hd'.pair ((hi.comp hx).pair (hj.comp hx)))))
  apply (Euler.pre grid.near ((hi.comp hx).pair (hR.pair (.const (1,0,1))))).of_eq
  intro a
  simp [grid]

variable {F : Pt → Pt} {o : Oracle} {e i j w d : ℕ} {x : Pt}

theorem fieldProbe_sound (hv : Accurate o e F) (hp : FieldProbe o e i j w d)
    (hx : ‖x-pt i‖ ≤ 1/(d:ℝ)) : ‖F x - pt j‖ ≤ 1/(w:ℝ) := by
  obtain ⟨R,M,hb,hd,hw,he,hi,hj⟩ := hp
  have h₁ : (1:ℝ)/d ≤ 1 := one_div_le_one_div_of_le one_pos
    (by exact_mod_cast hd : (1:ℝ) ≤ d) |>.trans (by norm_num)
  have h₂ : ‖x‖ ≤ (R:ℝ)+1 := by linarith [norm_le_norm_sub_add x (pt i)]
  have h₃ := ((hv.bounds R M hb).lip _ _ h₂ (show ‖pt i‖ ≤ (R:ℝ)+1 by linarith)).trans
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  have h₄ := hv.approx d hd i j hj
  rw [norm_sub_rev] at h₄
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F (pt i)) _).trans
    ((add_le_add h₃ h₄).trans ?_)
  have he' : (w:ℝ)*(M+1) ≤ d := by exact_mod_cast he
  field_simp
  linarith

theorem fieldProbe_complete (hv : Accurate o e F) (hw : 0 < w) (x : Pt) :
    ∃ i j d, 0 < d ∧ FieldProbe o e i j w d ∧ ‖x-pt i‖ < 1/(d:ℝ) := by
  obtain ⟨R,hR⟩ := exists_nat_gt (‖x‖+1)
  obtain ⟨M,hM⟩ := hv.get R
  let d := w*(M+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp dense x (1/(d:ℝ)) (by positivity)
  rw [dist_eq_norm] at hi
  have h₁ : (1:ℝ)/d ≤ 1 := one_div_le_one_div_of_le one_pos
    (by exact_mod_cast hd : (1:ℝ) ≤ d) |>.trans (by norm_num)
  have h₂ : ‖pt i‖ < R := by
    linarith [norm_le_norm_add_norm_sub x (pt i),norm_sub_rev x (pt i)]
  obtain ⟨j,hj⟩ := hv.next d hd i
  exact ⟨i,j,d,hd,⟨R,M,hM,hd,hw,le_rfl,h₂,hj⟩,hi⟩

end Plane.Euler.Net
