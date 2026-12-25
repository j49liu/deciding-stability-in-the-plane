import Plane.FocalLie

/-! # The homological equation for a center

Integrating by parts reduces the exponent of the second coordinate by two.
At pure powers of the first coordinate, a second recurrence factors out a
power of the squared radius. Both recurrences divide only by positive integers.
-/
noncomputable section
namespace Plane.Focal
open Complex

variable {α : Type} {A : Subalgebra ℚ (α → ℝ)} {n : ℕ}
    {H G : Scalar α}

def Solves (A : Subalgebra ℚ (α → ℝ)) (n : ℕ) (H : Scalar α) :=
  ∃ (Q : Scalar α) (c : α → ℝ), Form A n Q ∧ c ∈ A ∧ (Odd n → c = 0) ∧
    ∀ a z, H a z = Lie Q J a z + c a * radial n a z

namespace Solves

theorem derivative (h : Form A n H) : Solves A n (Lie H J) := by
  exact ⟨H,0,h,A.zero_mem,fun _ => rfl,fun a z => by simp⟩

theorem add (h : Solves A n H) (k : Solves A n G) : Solves A n (H+G) := by
  obtain ⟨Q,c,hQ,hc,hco,hq⟩ := h
  obtain ⟨P,d,hP,hd,hdo,hp⟩ := k
  refine ⟨Q+P,c+d,hQ.add hP,A.add_mem hc hd,fun ho => by rw [hco ho,hdo ho,add_zero],?_⟩
  intro a z
  rw [hQ.lie_add hP]
  simp only [Pi.add_apply,hq,hp]
  ring

theorem smul (h : Solves A n H) {c : α → ℝ} (hc : c ∈ A) : Solves A n (scale c H) := by
  obtain ⟨P,d,hP,hd,hdo,hp⟩ := h
  refine ⟨scale c P,c*d,hP.smul hc,A.mul_mem hc hd,
    fun ho => by rw [hdo ho,mul_zero],?_⟩
  intro a z
  rw [hP.lie_smul]
  simp only [Pi.mul_apply,scale,hp]
  ring

theorem neg (h : Solves A n H) : Solves A n (-H) := by
  rw [show -H = scale (-1) H from by funext a z; simp [scale]]
  exact h.smul (A.neg_mem A.one_mem)

theorem mulRad (h : Solves A n H) : Solves A (n+2) (rad * H) := by
  obtain ⟨P,d,hP,hd,hdo,hp⟩ := h
  refine ⟨rad * P,d,by rw [Nat.add_comm]; exact (Form.radius A).mul hP,
      hd,fun ho => hdo (by obtain ⟨k,hk⟩ := ho; exact ⟨k-1,by omega⟩),?_⟩
  intro a z
  rw [(Form.radius A).lie_mul hP,rad_lie]
  simp only [Pi.mul_apply,Pi.add_apply,hp,Pi.zero_apply,rad_eq,radial,
    show 2*((n+2)/2) = 2+2*(n/2) by omega,pow_add]
  ring

theorem monoX (A : Subalgebra ℚ (α → ℝ)) (n : ℕ) : Solves A n (mon n 0) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨0,1,Form.zero _,A.one_mem,fun h => by simp at h,?_⟩
    intro a z
    simp [mon,lie_zero,radial]
  | one =>
    rw [show (mon 1 0 : Scalar α) = Lie (mon 0 1) J by
      funext a z; simp [mon_lie,mon,J]]
    exact derivative (Form.mono A 0 1)
  | more n ih _ =>
    rw [show (mon (n+2) 0 : Scalar α) = scale (fun _ => ((n+2:ℕ):ℝ)⁻¹)
        (Lie (mon (n+1) 1) J + scale (fun _ => ((n+1:ℕ):ℝ)) (rad * mon n 0)) by
      funext a z
      simp [scale,mon_lie,mon,rad,J,pow_succ]
      field_simp
      ring]
    exact ((derivative (Form.mono A (n+1) 1)).add
      (ih.mulRad.smul (natural A (n+1)))).smul (inverse A (n+2))

theorem mono (A : Subalgebra ℚ (α → ℝ)) (i j : ℕ) : Solves A (i+j) (mon i j) := by
  induction j using Nat.twoStepInduction generalizing i with
  | zero => exact monoX A i
  | one =>
    rw [show (mon i 1 : Scalar α) = scale (fun _ => ((i+1:ℕ):ℝ)⁻¹)
        (-(Lie (mon (i+1) 0) J)) by
      funext a z
      simp [scale,mon_lie,mon,J,pow_succ]
      field_simp]
    exact (derivative (Form.mono A (i+1) 0)).neg.smul (inverse A (i+1))
  | more j ih _ =>
    rw [show (mon i (j+2) : Scalar α) = scale (fun _ => ((i+1:ℕ):ℝ)⁻¹)
        (scale (fun _ => ((j+1:ℕ):ℝ)) (mon (i+2) j) + -(Lie (mon (i+1) (j+1)) J)) by
      funext a z
      simp [scale,mon_lie,mon,J,pow_succ]
      field_simp
      ring]
    have h := (ih (i+2)).smul (natural A (j+1))
    have k := (derivative (Form.mono A (i+1) (j+1))).neg
    rw [show i+2+j = i+(j+2) by omega] at h
    rw [show i+1+(j+1) = i+(j+2) by omega] at k
    exact (h.add k).smul (inverse A (i+1))

end Solves

/-- The only obstruction to an angular primitive of a binary form is a radial
term of even degree. Its coefficient lies in the original rational algebra. -/
theorem Form.solve (h : Form A n H) :
    ∃ (Q : Scalar α) (c : α → ℝ), Form A n Q ∧ c ∈ A ∧ (Odd n → c = 0) ∧
      ∀ a z, H a z = Lie Q J a z + c a * radial n a z := by
  change Solves A n H
  induction h with
  | zero n => simpa only [lie_zero] using Solves.derivative (Form.zero (A := A) n)
  | term hc i j => exact (Solves.mono A i j).smul hc
  | add _ _ ih ig => exact ih.add ig

end Plane.Focal
