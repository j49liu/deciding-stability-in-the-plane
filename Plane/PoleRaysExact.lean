import Plane.PoleRaysBound

/-! # Exact primitive recursive evaluation at rational points -/
noncomputable section
namespace Plane.Euler.Disk
open Finset Plane.Jet Plane.Evolution.PolynomialChart Scalar.Numeric

structure Syntax where
  degree : ℕ → ℕ
  index : ℕ → ℕ → ℕ → ℕ
  degree_pr : Primrec degree
  index_pr : Primrec (fun z : ℕ × ℕ × ℕ => index z.1 z.2.1 z.2.2)

namespace Syntax
variable (S : Syntax)

def coeff (e j i : ℕ) := point (S.index e j i)
def vector (e : ℕ) := field (S.degree e) (S.coeff e)

private theorem coord {α : Type} [Primcodable α] {f : α → ℕ} (h : Primrec f)
    (j : Fin 2) : Exact (fun a => ((vec (point (f a)) j):ℂ)) := by
  fin_cases j
  · exact ⟨_,Primrec.fst.comp (Net.unpack_pr.comp h),fun _ => rfl⟩
  · exact ⟨_,Primrec.snd.comp (Net.unpack_pr.comp h),fun _ => rfl⟩

private theorem scalar (j : Fin 2) :
    Exact (fun p : ℕ × ℕ => ((vec (S.vector p.1 (point p.2)) j):ℂ)) := by
  have hs : Exact (fun p : ℕ × ℕ => ((speed (S.degree p.1) (point p.2)):ℂ)) := by
    have hl : Exact (fun p : ℕ × ℕ => ((‖point p.2‖^2 : ℝ):ℂ)) :=
      ⟨_,lenQ_pr.comp .snd,fun _ => by simp [readQ]⟩
    simp only [speed,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_one] at *
    exact ((Exact.one.add hl).pow (S.degree_pr.comp .fst)).inv
  let m (p : ℕ × ℕ) (n i : ℕ) := ((vec (point p.2) 0):ℂ)^i *
    ((vec (point p.2) 1):ℂ)^(1+n-i) * ((vec (S.coeff p.1 (1+n) i) j):ℂ)
  have h : Exact (fun p : ℕ × ℕ =>
      ∑ n ∈ range (S.degree p.1), ∑ i ∈ range (1+n+1), m p n i) := by
    apply Exact.sum (S.degree_pr.comp .fst)
    apply Exact.sum (Primrec.succ.comp (Primrec.nat_add.comp (.const 1) .snd))
    have hpt : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp .fst)
    have hn : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 1+p.1.2) :=
      Primrec.nat_add.comp (.const 1) (Primrec.snd.comp .fst)
    have he : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp .fst)
    have hc := S.index_pr.comp (he.pair (hn.pair .snd))
    exact (((coord hpt 0).pow .snd).mul
      ((coord hpt 1).pow (Primrec.nat_sub.comp hn .snd))).mul (coord hc j)
  convert! hs.mul h using 1
  funext p
  fin_cases j <;> simp only [vector,field,plane,forms,shift_sum,m,Fin.zero_eta,Fin.mk_one,
    vec_zero,vec_one,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.re_sum,Complex.im_sum,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]

theorem program : ∃ V : ℕ × ℕ → ℕ, Primrec V ∧ ∀ e i, point (V (e,i)) = S.vector e (point i) := by
  obtain ⟨r,hr,he⟩ := S.scalar 0
  obtain ⟨u,hu,hv⟩ := S.scalar 1
  refine ⟨fun p => Encodable.encode (r p,u p),Primrec.encode.comp (hr.pair hu),?_⟩
  intro e i
  apply Complex.ext <;> simp only [point_re,point_im,Net.unpack_encode]
  · exact Complex.ofReal_injective (he (e,i))
  · exact Complex.ofReal_injective (hv (e,i))

end Syntax
end Plane.Euler.Disk
