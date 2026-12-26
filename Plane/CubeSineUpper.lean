import Plane.CubeSineParse
import Plane.CubeSineBounds
import Plane.CubeSineValue

/-! # Stability upper bounds for arbitrary input expressions

The domain test allows sine with arbitrary arguments. The equilibrium
condition is tested by requiring approximations to zero at every precision.
In the GAS index set malformed trees and nonequilibria are rejected.
-/
noncomputable section
namespace Plane.Euler.Cube.SineCode
open Scalar Numeric Rates

variable {n : ℕ}

def oracle (n : ℕ) : Net.Oracle := ⟨cap n,point n,cap_re n,point_re n⟩

theorem accurate (p : System n) : Accurate (oracle n) (code p) (field p) :=
  ⟨cap_exists n _,fun _ _ => cap_bounds p,fun _ hd => get_point p hd,
    fun _ hd _ _ => approx p hd⟩

def Domain (n e : ℕ) := ∃ p : System n, code p = e ∧ field p 0 = 0

def Stable (n e : ℕ) :=
  ∃ p : System n, code p = e ∧ field p 0 = 0 ∧ ODE.GAS (field p)

def vector (n e : ℕ) := field (parse n e)

@[simp] theorem vector_code (p : System n) : vector n (code p) = field p := by
  rw [vector,parse_code]

theorem stable_code (p : System n) (h : field p 0 = 0) :
    Stable n (code p) ↔ ODE.GAS (field p) := by
  refine ⟨?_,fun hg => ⟨_,rfl,h,hg⟩⟩
  rintro ⟨q,hq,_,hg⟩
  exact code_injective hq ▸ hg

theorem upper (n : ℕ) :
    Upper PiThree (Domain n) (fun e => ODE.LS (vector n e)) ∧
    Upper SigmaThree (Domain n) (fun e => ODE.LAS (vector n e)) ∧
    Upper PiTwo (Domain n) (fun e => ODE.GAS (vector n e)) := by
  apply Cube.upper (o := oracle n)
  · exact fun e _ => ((smooth (parse n e)).of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)).locallyLipschitz
  · rintro _ ⟨p,rfl,h⟩
    rwa [vector_code]
  rintro _ ⟨p,rfl,_⟩
  rw [vector_code]
  exact accurate p

private def origin (n : ℕ) := encode (n := n) (fun _ => natQ 0)

private theorem at_origin (n : ℕ) : pt n (origin n) = 0 := by
  funext j
  simp [pt,origin]

private def near (n e k : ℕ) :=
  ∃ j, point n e (k+1) (origin n) j ∧ ‖pt n j‖ < (2:ℝ)/((k:ℝ)+1)

private theorem near_re (n : ℕ) : Enumerable (near n) := by
  unfold Enumerable near
  apply enum_exists
  have he := Primrec.fst (α := ℕ × ℕ) (β := ℕ)
  have hk := Primrec.succ.comp (Primrec.snd.comp he)
  apply both (Euler.pre (point_re n)
    ((Primrec.fst.comp he).pair (hk.pair ((Primrec.const (origin n)).pair .snd))))
  exact ((norm_lt_pr ((unpack_pr n).comp .snd) (Net.rat_pr.comp (.const 2) hk)).of_eq
    (fun _ => by simp [Net.rat_val]; rfl)).computablePred.to_re

private theorem equilibrium (p : System n) :
    (∀ k, near n (code p) k) ↔ field p 0 = 0 := by
  constructor
  · intro h
    by_contra hz
    have hp := norm_pos_iff.mpr hz
    obtain ⟨k,hk⟩ := exists_nat_gt (3/‖field p 0‖)
    obtain ⟨j,hj,hh⟩ := h k
    have hu := approx p (Nat.succ_pos k) hj
    rw [at_origin,Nat.cast_succ,norm_sub_rev] at hu
    have hlt : ‖field p 0‖ < 3/((k:ℝ)+1) := by
      apply (norm_le_norm_sub_add (field p 0) (pt n j)).trans_lt
      convert! add_lt_add_of_le_of_lt hu hh using 1
      ring
    nlinarith [(lt_div_iff₀ (by positivity : (0:ℝ) < k+1)).mp hlt,(div_lt_iff₀ hp).mp hk]
  intro hz k
  obtain ⟨j,hj⟩ := get_point p (Nat.succ_pos k) (origin n)
  have hu := approx p (Nat.succ_pos k) hj
  rw [at_origin,hz,sub_zero,Nat.cast_succ] at hu
  exact ⟨j,hj,hu.trans_lt (div_lt_div_of_pos_right one_lt_two (by positivity))⟩

/-- A single Π₂ predicate on all natural numbers, with no promise on
the grammar of the input or on the value of the vector field at zero. -/
theorem gas_upper (n : ℕ) : PiTwo (Stable n) := by
  obtain ⟨Q,hQ,hq⟩ := (upper n).2.2
  obtain ⟨R,hR,hr⟩ := Index.all_of_pi hQ
  let test (e k : ℕ) := (∃ p : System n, code p = e) ∧ near n e k ∧ R e k
  have ht : Enumerable test :=
    both (Euler.pre (P := fun e => ∃ p : System n, code p = e) (grammar n).computablePred.to_re .fst) (both (near_re n) hR)
  suffices he : Stable n = (fun e => ∀ k, test e k) by
    rw [he]
    exact Index.pi_all ht
  funext e
  apply propext
  constructor
  · rintro ⟨p,rfl,hz,hg⟩ k
    have hq' := hq (code p) ⟨p,rfl,hz⟩
    simp only [vector_code] at hq'
    exact ⟨⟨p,rfl⟩,(equilibrium p).mpr hz k,(hr _).mp (hq'.mpr hg) k⟩
  intro h
  obtain ⟨p,rfl⟩ := (h 0).1
  have hz := (equilibrium p).mp fun k => (h k).2.1
  have hq' := hq (code p) ⟨p,rfl,hz⟩
  simp only [vector_code] at hq'
  exact ⟨p,rfl,hz,hq'.mp ((hr _).mpr fun k => (h k).2.2)⟩

end Plane.Euler.Cube.SineCode
