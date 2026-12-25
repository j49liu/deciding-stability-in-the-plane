import Plane.QuinticNames

/-!
# Example 6.9. Stability with polynomial coefficients supplied by programs

A sparse polynomial is a list of exponent pairs and coefficients.
Each program returns both coefficient lists at the requested precision.
We prove hardness even with this fixed monomial support and convergence
of every forward orbit.
-/

noncomputable section
namespace Plane.Quintic
open Scalar Machine Scalar.Numeric Encodable Nat.Partrec Nat.Partrec.Code

theorem only_zero (a : ℝ) (z : ℂ) : field a z = 0 ↔ z = 0 := by
  refine ⟨fun hz => ?_,by rintro rfl; exact field_zero _⟩
  have h : ODE.Solves (field a) z (fun _ => z) :=
    ⟨rfl,fun t _ => by simpa [hz] using hasDerivWithinAt_const t (Set.Ici (0:ℝ)) z⟩
  exact tendsto_nhds_unique tendsto_const_nhds (converges h)

theorem jacobian (a : ℝ) :
    HasFDerivAt (field a) ((-a^2) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hg : Differentiable ℝ (gain a) := by
    have hr : Differentiable ℝ (fun z : ℂ => ‖z‖^2) :=
      (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero
    unfold gain
    fun_prop
  have hs : Differentiable ℝ shear := by unfold shear; fun_prop
  have he : field a = fun z => gain a z • z + ((z.im*shear z:ℝ):ℂ) := by
    funext z
    apply Complex.ext <;> simp only [field,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,add_zero]
  rw [he]
  have h := ((hg 0).hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0:ℂ))).add
    (Complex.ofRealCLM.hasFDerivAt.comp 0
      (Complex.imCLM.hasFDerivAt.mul (hs 0).hasFDerivAt))
  convert! h using 1
  ext z
  simp [gain,shear]

abbrev Terms (R : Type) := List ((ℕ × ℕ) × R)
abbrev Table (R : Type) := Terms R × Terms R

def tailX : Terms QCode :=
  [((1,2),natQ 1),((3,0),negQ (natQ 1)),((2,1),natQ 1),
   ((5,0),negQ (natQ 2)),((3,2),negQ (natQ 4)),((1,4),negQ (natQ 2)),((0,5),natQ 1)]
def tailY : Terms QCode :=
  [((0,3),natQ 1),((2,1),negQ (natQ 1)),((4,1),negQ (natQ 2)),
   ((2,3),negQ (natQ 4)),((0,5),negQ (natQ 2))]

def decodeTerms (p : Terms QCode) : Terms ℝ := p.map fun t => (t.1,val t.2)

def coefficients (a : ℝ) : Table ℝ :=
  (((1,0),-a^2)::decodeTerms tailX, ((0,1),-a^2)::decodeTerms tailY)

def evaluate (p : Terms ℝ) (z : ℂ) : ℝ :=
  (p.map fun t => t.2 * z.re^t.1.1 * z.im^t.1.2).sum

def DegreeFive (p : Terms ℝ) :=
  (p.map Prod.fst).Nodup ∧
  (∀ t ∈ p, t.1.1 + t.1.2 ≤ 5) ∧
  ∃ t ∈ p, t.1.1 + t.1.2 = 5 ∧ t.2 ≠ 0

theorem degree (a : ℝ) :
    DegreeFive (coefficients a).1 ∧ DegreeFive (coefficients a).2 := by
  norm_num [DegreeFive,coefficients,decodeTerms,tailX,tailY]

theorem polynomial (a : ℝ) (z : ℂ) :
    field a z = ⟨evaluate (coefficients a).1 z,evaluate (coefficients a).2 z⟩ := by
  apply Complex.ext <;> norm_num [coefficients,evaluate,decodeTerms,tailX,tailY,
    field,gain,shear,norm_sq] <;> ring

def Close (n : ℕ) (p : Terms QCode) (P : Terms ℝ) :=
  List.Forall₂ (fun t u => t.1 = u.1 ∧ |val t.2 - u.2| ≤ 1/(2:ℝ)^n) p P

def approxTable (e n : ℕ) : Table QCode :=
  let q := negQ (mulQ (approx e n) (approx e n))
  (((1,0),q)::tailX, ((0,1),q)::tailY)

theorem table_pr : Primrec₂ approxTable := by
  have hq : Primrec (fun p : ℕ × ℕ => negQ (mulQ (approx p.1 p.2) (approx p.1 p.2))) :=
    negQ_pr.comp (mulQ_pr.comp approx_pr approx_pr)
  exact (Primrec.list_cons.comp ((Primrec.const _).pair hq) (.const tailX)).pair
    (Primrec.list_cons.comp ((Primrec.const _).pair hq) (.const tailY))

private theorem exact_tail (n : ℕ) (p : Terms QCode) : Close n p (decodeTerms p) := by
  induction p with
  | nil => exact .nil
  | cons t ts h =>
    exact List.Forall₂.cons ⟨rfl,by rw [sub_self,abs_zero]; positivity⟩ h

theorem table_accuracy (e n : ℕ) :
    Close n (approxTable e n).1 (coefficients (param e)).1 ∧
    Close n (approxTable e n).2 (coefficients (param e)).2 :=
  ⟨List.Forall₂.cons ⟨rfl,(accuracy e n).2⟩ (exact_tail n tailX),
    List.Forall₂.cons ⟨rfl,(accuracy e n).2⟩ (exact_tail n tailY)⟩


def TableName (c : Code) (a : ℝ) :=
  ∀ n : ℕ, ∃ p : Table QCode, encode p ∈ c.eval n ∧
    Close n p.1 (coefficients a).1 ∧ Close n p.2 (coefficients a).2

theorem table_names : ∃ c : ℕ → Code, Primrec c ∧ ∀ e, TableName (c e) (param e) := by
  obtain ⟨c,hc,he⟩ := programs table_pr
  exact ⟨c,hc,fun e n => ⟨approxTable e n,he e n,table_accuracy e n⟩⟩

/-- All inputs of the reduction meet the degree and global attraction
promises. Both affirmative and negative instances have computable names. -/
theorem coefficient_example :
    (∀ a : ℝ, DegreeFive (coefficients a).1 ∧ DegreeFive (coefficients a).2 ∧
      (∀ z, field a z = ⟨evaluate (coefficients a).1 z,evaluate (coefficients a).2 z⟩) ∧
      (∀ z, field a z = 0 ↔ z = 0) ∧ (∀ z, ODE.Basin (field a) z) ∧
      (∀ z γ, ODE.Solves (field a) z γ → Filter.Tendsto γ Filter.atTop (nhds 0)) ∧
      (ODE.LS (field a) ↔ a ≠ 0)) ∧
    (∃ c : ℕ → Code, Primrec c ∧ ∀ e,
      TableName (c e) (param e) ∧ (ODE.LS (field (param e)) ↔ Predicate e)) ∧
    ¬ Solver ODE.LS TableName ∧ ¬ Solver ODE.LAS TableName ∧ ¬ Solver ODE.GAS TableName := by
  obtain ⟨c,hc,hn⟩ := table_names
  exact ⟨fun a => ⟨(degree a).1,(degree a).2,polynomial a,only_zero a,basin a,
    fun _ _ h => converges h,ls_iff a⟩,
    ⟨c,hc,fun e => ⟨hn e,(ls_iff _).trans (param_ne _)⟩⟩,
    no_solver table_names ls_iff,no_solver table_names las_iff,no_solver table_names gas_iff⟩

end Plane.Quintic
