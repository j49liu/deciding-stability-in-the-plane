import Plane.PadSine

/-! # Mixed derivatives in all padded coordinates -/
noncomputable section
namespace Plane.Pad
open Euler.Net
open scoped ContDiff
variable {n : ℕ}

def axis : Axis n → Pt × Extra n
  | .inl j => (Approx.axis (decide (j = 1)),0)
  | .inr j => (0,Pi.single j 1)

def mixed : List (Axis n) → (Pt × Extra n → ℝ) → Pt × Extra n → ℝ
  | [], f => f
  | j :: w, f => fun z => fderiv ℝ (mixed w f) z (axis j)

/-- A component depends on at most two coordinates. The other directions
are constant on every cell of its approximation table. -/
def projection : Axis n → (Pt × Extra n) →L[ℝ] Pt
  | .inl _ => ContinuousLinearMap.fst ℝ _ _
  | .inr j => ContinuousLinearMap.pi fun k =>
      if k = 0 then (ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.snd ℝ Pt (Extra n)) else 0

theorem projection_norm (i : Axis n) (x : Pt × Extra n) : ‖projection i x‖ ≤ ‖x‖ := by
  rw [Prod.norm_def]
  cases i with
  | inl => exact le_max_left _ _
  | inr j =>
    rw [norm_point]
    simp [projection]
    exact Or.inr (norm_le_pi_norm x.2 j)

def relevant : Axis n → Axis n → Bool
  | .inl _, .inl _ => true
  | .inr i, .inr j => decide (i = j)
  | _, _ => false

def which : Axis n → Bool
  | .inl j => decide (j = 1)
  | .inr _ => false

theorem projection_axis (i j : Axis n) :
    projection i (axis j) = if relevant i j then Approx.axis (which j) else 0 := by
  cases i with
  | inl i => cases j <;> rfl
  | inr i =>
    cases j with
    | inl j =>
      ext k
      fin_cases k <;> simp [projection,axis,relevant]
    | inr j =>
      ext k
      by_cases h : i = j <;> fin_cases k <;>
        simp [projection,axis,which,relevant,h,Approx.axis]

def uses (i : Axis n) (w : List (Axis n)) : Bool :=
  List.recOn w true (fun j _ b => relevant i j && b)

theorem uses_pr (i : Axis n) : Primrec (uses i) :=
  Primrec.list_rec .id (.const true) (h := fun _ t => relevant i t.1 && t.2.2)
    (Primrec.and.comp ((Primrec.dom_finite (relevant i)).comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp (Primrec.snd.comp .snd))).to₂

theorem mixed_projection (i : Axis n) {f : Pt → ℝ} (hs : ContDiff ℝ ∞ f)
    (w : List (Axis n)) :
    mixed w (f ∘ projection i) =
      if uses i w then Approx.mixed (w.map which) f ∘ projection i else 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [mixed,ih,show uses i (j::w) = (relevant i j && uses i w) from rfl]
    cases hu : uses i w with
    | false => simp; rfl
    | true =>
      funext x
      simp only [ite_true,Bool.and_true,List.map_cons]
      rw [fderiv_comp x ((Approx.mixed_smooth hs _).differentiable (by simp) _)
        (projection i).differentiableAt,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.fderiv,projection_axis]
      cases relevant i j <;> simp [Approx.mixed]

end Plane.Pad
