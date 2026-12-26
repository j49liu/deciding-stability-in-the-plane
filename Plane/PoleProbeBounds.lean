import Plane.PoleRaysPrograms
import Plane.ProbeCoords

/-! # Effective evaluation of the original polynomial before changing speed -/
noncomputable section
namespace Plane.Euler.Disk.Syntax
open Evolution.PolynomialChart Net Jet Scalar.Numeric Finset
open Escape (coords)
variable (S : Syntax)

def rawField (e : ℕ) := raw (S.degree e) (S.coeff e)

theorem raw_program : ∃ V : ℕ × ℕ → ℕ, Primrec V ∧
    ∀ e i, pt (V (e,i)) = pointField (S.rawField e) (pt i) := by
  obtain ⟨V,hV,h⟩ := S.program
  have hl : Exact (fun p : ℕ × ℕ => ((‖point p.2‖^2 : ℝ):ℂ)) :=
    ⟨_,lenQ_pr.comp .snd,fun _ => by simp [readQ]⟩
  have he (j : Fin 2) :
      Exact (fun p : ℕ × ℕ => (vec (S.rawField p.1 (point p.2)) j : ℂ)) := by
    have hv : Exact (fun p : ℕ × ℕ => (vec (point (V p)) j : ℂ)) := by
      fin_cases j
      · exact ⟨_,Primrec.fst.comp (unpack_pr.comp hV),fun _ => rfl⟩
      · exact ⟨_,Primrec.snd.comp (unpack_pr.comp hV),fun _ => rfl⟩
    convert! ((Exact.one.add hl).pow (S.degree_pr.comp .fst)).mul hv using 1
    funext ⟨e,i⟩
    rw [h]
    have he : (1+‖point i‖^2)^(S.degree e) • S.vector e (point i) = S.rawField e (point i) := by
      change _ • (speed (S.degree e) (point i) • S.rawField e (point i)) = _
      rw [smul_smul,speed,mul_inv_cancel₀ (by positivity),one_smul]
    rw [← he]
    fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,vec_zero,vec_one,
      Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_add,Complex.ofReal_one]
  obtain ⟨u,hu,ha⟩ := he 0
  obtain ⟨v,hv,hb⟩ := he 1
  refine ⟨fun p => Encodable.encode (u p,v p),Primrec.encode.comp (hu.pair hv),?_⟩
  intro e i
  have hi : coords.symm (pt i) = point i := by apply Complex.ext <;> rfl
  unfold pointField
  rw [hi]
  funext k
  fin_cases k <;> simp only [Fin.zero_eta,Fin.mk_one,pt_zero,pt_one,unpack_encode,coord_re,coord_im]
  · exact Complex.ofReal_injective (ha (e,i))
  · exact Complex.ofReal_injective (hb (e,i))

def ceiling (e R : ℕ) := 2 * fieldBound (S.index e) (S.degree e) (2*(R+1))

theorem ceiling_pr : Primrec₂ S.ceiling :=
  (Primrec.nat_mul.comp (.const 2) (S.bound_pr.comp (Primrec.fst.pair
    (Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp .snd))))).to₂

theorem raw_bound (e R : ℕ) : Bounds (pointField (S.rawField e)) R (S.ceiling e R) := by
  let r := 2*(R+1)
  let B := fieldBound (S.index e) (S.degree e) r
  have hb : Est r B (S.rawField e) := by
    let n := ∑ j ∈ range (S.degree e), formBound (S.index e) r (1+j)
    have he : Est r n (S.rawField e) := by
      unfold rawField raw
      simp only [shift_sum]
      exact Est.sum (fun j => estimate_form (S.index e) r (1+j))
    have h : (n:ℝ) ≤ B := by
      exact_mod_cast (Nat.le_mul_of_pos_left n (by positivity :
        0 < 2 * (2*(2*(r+1)))^(S.degree e)))
    intro x y hx hy
    exact ⟨(he x y hx hy).1.trans h,(he x y hx hy).2.trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩
  have hr (x : Pt) (hx : ‖x‖ ≤ R+(1:ℝ)) : ‖coords.symm x‖ ≤ r+(1:ℝ) := by
    unfold r
    push_cast
    linarith [norm_uncoords x]
  change Bounds _ _ (2*B)
  constructor
  · intro x hx
    apply (norm_coords _).trans
    apply (hb _ _ (hr x hx) (hr x hx)).1.trans
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) B]
  · intro x y hx hy
    unfold pointField
    rw [← map_sub]
    refine (norm_coords _).trans ((hb _ _ (hr x hx) (hr y hy)).2.trans ?_)
    rw [← map_sub]
    push_cast
    exact (mul_le_mul_of_nonneg_left (norm_uncoords (x-y)) (Nat.cast_nonneg _)).trans_eq
      (by ring)

end Plane.Euler.Disk.Syntax
