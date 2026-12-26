import Plane.FocalAlgebraic
import Plane.IsolateBezout

/-! # Two-variable polynomials with effective real algebraic coefficients -/
noncomputable section
namespace Plane.Isolates.Level
open Polynomial Finset
open Plane.Focal.Exact (algebraicNames algebraic_range)

abbrev K := ↥(algebraicClosure ℚ ℝ)
abbrev Bi := Polynomial (Polynomial K)
abbrev Term := ℕ × ℕ × ℕ
abbrev Code := List Term

def read := algebraicNames.val

def lift (n : ℕ) : K :=
  ⟨read n,mem_algebraicClosure_iff.mpr ((algebraic_range _).mp ⟨n,rfl⟩)⟩

theorem lift_onto (x : K) : ∃ n, lift n = x := by
  obtain ⟨n,hn⟩ := (algebraic_range x).mpr (mem_algebraicClosure_iff.mp x.property)
  exact ⟨n,Subtype.ext hn⟩

def term (v : Term) : Bi := C (C (lift v.2.2) * X^v.1) * X^v.2.1
def represent (p : Code) : Bi := (p.map term).sum

theorem onto (P : Bi) : ∃ p, represent p = P := by
  induction P using Polynomial.induction_on' with
  | add p q ih ik =>
    obtain ⟨u,rfl⟩ := ih
    obtain ⟨v,rfl⟩ := ik
    exact ⟨u++v,by simp [represent]⟩
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q ih ik =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := ik
      exact ⟨u++v,by rw [map_add,← hu,← hv];simp [represent]⟩
    | monomial i c =>
      obtain ⟨n,rfl⟩ := lift_onto c
      exact ⟨[(i,j,n)],by simp [represent,term,C_mul_X_pow_eq_monomial]⟩

def κ : K →+* ℝ := (algebraicClosure ℚ ℝ).val.toRingHom
def ev (t u : ℝ) : Bi →+* ℝ := eval₂RingHom (eval₂RingHom κ t) u

@[simp] theorem ev_C (t u : ℝ) (x : K[X]) : ev t u (C x) = eval₂RingHom κ t x :=
  eval₂_C _ _
@[simp] theorem ev_X (t u : ℝ) : ev t u X = u := eval₂_X _ _

@[simp] theorem run_C (t : ℝ) (x : K) : eval₂RingHom κ t (C x) = (x:ℝ) :=
  eval₂_C _ _
@[simp] theorem run_X (t : ℝ) : eval₂RingHom κ t X = t := eval₂_X _ _

@[simp] theorem lift_coe (n : ℕ) : (lift n:ℝ) = read n := rfl

def run (p : Code) (t u : ℝ) := ev t u (represent p)
def slope (p : Code) (t u : ℝ) := ev t u (derivative (represent p))

@[simp] theorem run_nil (t u : ℝ) : run [] t u = 0 := by simp [run,represent]
@[simp] theorem slope_nil (t u : ℝ) : slope [] t u = 0 := by simp [slope,represent]

@[simp] theorem run_cons (v : Term) (p : Code) (t u : ℝ) :
    run (v::p) t u = read v.2.2 * t^v.1 * u^v.2.1 + run p t u := by
  simp [run,represent,term]

@[simp] theorem slope_cons (v : Term) (p : Code) (t u : ℝ) :
    slope (v::p) t u = read v.2.2 * t^v.1 * v.2.1 * u^(v.2.1-1) + slope p t u := by
  rw [slope,show represent (v::p) = C (C (lift v.2.2) * X^v.1) * X^v.2.1 + represent p by
    simp [represent,term],_root_.map_add,derivative_C_mul_X_pow]
  simp [slope]

theorem run_hasDeriv (p : Code) (t u : ℝ) : HasDerivAt (run p t) (slope p t u) u := by
  induction p with
  | nil => simpa only [show run [] t = fun _ => 0 by funext; simp, slope_nil] using
      (hasDerivAt_const u (0:ℝ))
  | cons v p ih =>
    have he : run (v::p) t = fun u => read v.2.2 * t^v.1 * u^v.2.1 + run p t u :=
      funext (run_cons v p t)
    rw [he,slope_cons]
    convert! (((hasDerivAt_id' u).pow v.2.1).const_mul (read v.2.2 * t^v.1)).add ih using 1
    simp [mul_assoc]

theorem run_cont (p : Code) : Continuous (fun z : ℝ × ℝ => run p z.1 z.2) := by
  induction p with
  | nil => simp [continuous_const]
  | cons v p ih => simp only [run_cons];exact Continuous.add (by fun_prop) ih

def weight (p : Code) : ℕ := (p.map (fun v => v.1 + v.2.1)).sum
def bound (p : Code) : ℝ := (p.map (fun v =>
    (1+read v.2.2 ^ 2) * ((v.1+v.2.1:ℕ):ℝ))).sum

@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem weight_cons (v : Term) (p : Code) :
    weight (v::p) = v.1 + v.2.1 + weight p := rfl
@[simp] theorem bound_nil : bound [] = 0 := rfl
@[simp] theorem bound_cons (v : Term) (p : Code) :
    bound (v::p) = (1+read v.2.2 ^ 2) * ((v.1+v.2.1:ℕ):ℝ) + bound p := rfl

theorem bound_nonneg (p : Code) : 0 ≤ bound p := by
  unfold bound
  apply List.sum_nonneg
  intro x hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  positivity

end Plane.Isolates.Level
