import Plane.CubeGrid

/-! # Finite-dimensional stability tests from point and box routines

The oracle returns a rational vector on input of a rational point,
and a bound for both the speed and Lipschitz constant on each box.
Only indices satisfying the promise need have accurate, total routines.
-/
noncomputable section
namespace Plane.Euler.Cube
open Scalar Rates Scalar.Numeric
open Net (Oracle)

def update (n d i j : ℕ) :=
  encode (fun k => Net.shift d (unpack n i k) (unpack n j k))

theorem update_pr (n : ℕ) : Primrec (fun z : ℕ × ℕ × ℕ => update n z.1 z.2.1 z.2.2) := by
  have hp := Primrec.fst (α := ℕ × ℕ × ℕ) (β := Fin n)
  have hd := invQ_pr.comp (natQ_pr.comp (Primrec.fst.comp hp))
  have hi := Primrec.fin_app.comp ((unpack_pr n).comp (Primrec.fst.comp (Primrec.snd.comp hp))) .snd
  have hj := Primrec.fin_app.comp ((unpack_pr n).comp (Primrec.snd.comp (Primrec.snd.comp hp))) .snd
  exact (encode_pr n).comp (Primrec.fin_curry.mpr (addQ_pr.comp hi (mulQ_pr.comp hd hj)).to₂)

theorem update_pt (n d i j : ℕ) :
    pt n (update n d i j) = pt n i + ((1:ℝ)/d) • pt n j := by
  funext k
  simp only [pt,update,unpack_encode,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Net.shift,add_val,mul_val,inv_val,nat_val,one_div]

structure Accurate {n : ℕ} (o : Oracle) (e : ℕ) (F : V n → V n) : Prop where
  get : ∀ R, ∃ M, o.bound e R M
  bounds : ∀ R M, o.bound e R M → Bounds F R M
  next : ∀ d, 0 < d → ∀ i, ∃ j, o.value e d i j
  approx : ∀ d, 0 < d → ∀ i j, o.value e d i j → ‖pt n j - F (pt n i)‖ ≤ (1:ℝ)/d

def step (n : ℕ) (o : Oracle) (e d i j : ℕ) := ∃ k, o.value e d i k ∧ update n d i k = j

theorem step_re (n : ℕ) (o : Oracle) :
    REPred (fun z : ℕ × ℕ × ℕ × ℕ => step n o z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold step
  apply Index.project_enumerable (P := fun (z : ℕ × ℕ × ℕ × ℕ) k =>
    o.value z.1 z.2.1 z.2.2.1 k ∧ update n z.2.1 z.2.2.1 k = z.2.2.2)
  have hp := Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ)
  have hd := Primrec.fst.comp (Primrec.snd.comp hp)
  have hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hp))
  have hj := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))
  have h₁ := pre (P := fun z : ℕ × ℕ × ℕ × ℕ => o.value z.1 z.2.1 z.2.2.1 z.2.2.2)
    o.value_re ((Primrec.fst.comp hp).pair (hd.pair (hi.pair .snd)))
  exact both h₁
    (Primrec.eq.comp ((update_pr n).comp (hd.pair (hi.pair .snd))) hj).computablePred.to_re

def routines (n : ℕ) (o : Oracle) : Routines := ⟨o.bound,step n o,o.bound_re,step_re n o⟩

variable {n : ℕ} {o : Oracle}

theorem valid {e : ℕ} {F : V n → V n} (h : Accurate o e F) :
    Valid (grid n) (routines n o) e F := by
  refine ⟨h.get,h.bounds,?_,?_⟩
  · intro d hd i
    obtain ⟨k,hk⟩ := h.next d hd i
    exact ⟨_,k,hk,rfl⟩
  · rintro d hd i _ ⟨k,hk,rfl⟩
    change ‖pt n (update n d i k) - (pt n i + ((1:ℝ)/d) • F (pt n i))‖ ≤ _
    rw [update_pt,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg
      (by positivity),sq]
    exact mul_le_mul_of_nonneg_left (h.approx _ hd _ _ hk) (by positivity)

theorem upper {D : ℕ → Prop} {X : ℕ → V n → V n}
    (hF : ∀ e, D e → LocallyLipschitz (X e)) (hz : ∀ e, D e → X e 0 = 0)
    (hv : ∀ e, D e → Accurate o e (X e)) :
    Upper PiThree D (fun e => ODE.LS (X e)) ∧ Upper SigmaThree D (fun e => ODE.LAS (X e)) ∧
      Upper PiTwo D (fun e => ODE.GAS (X e)) :=
  ode_upper hF hz (fun e h => valid (hv e h))

end Plane.Euler.Cube
