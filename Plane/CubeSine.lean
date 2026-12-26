import Plane.CubeSineUpper
import Plane.CubePadEscape
import Plane.PadTerm

/-! # GAS for finite arithmetic and sine formulas in every dimension at least two

The translation preserves every component code of the padded reduction.
The lower bound thus holds with all the global promises and the stronger
requirement that each sine argument vanish at zero.
-/
noncomputable section
namespace Plane.Euler.Cube.SineCode
open Scalar
open Pad (Extra)
variable {n : ℕ}

def rename (n : ℕ) : SineTerm → Expr (2+n)
  | .const z => .const z
  | .coord i => .coord ((label n).symm (.inl i))
  | .add a b => .add (rename n a) (rename n b)
  | .mul a b => .mul (rename n a) (rename n b)
  | .sin a => .sin (rename n a)

theorem rename_code (n : ℕ) (a : SineTerm) : (rename n a).code = a.code := by
  induction a with
  | const z => rfl
  | coord i => rfl
  | add a b ha hb | mul a b ha hb => simp only [rename,SineTerm.code,Expr.code,ha,hb]
  | sin a ha => simp only [rename,SineTerm.code,Expr.code,ha]

theorem rename_eval (a : SineTerm) (x : V (2+n)) :
    (rename n a).eval x = a.eval (blocks n x).1 := by
  induction a with
  | const z => rfl
  | coord i => rfl
  | add a b ha hb | mul a b ha hb => simp only [rename,SineTerm.eval,Expr.eval,ha,hb]
  | sin a ha => simp only [rename,SineTerm.eval,Expr.eval,ha]

theorem rename_valid (n : ℕ) (a : SineTerm) : (rename n a).valid ↔ a.valid := by
  induction a with
  | const z => rfl
  | coord i => rfl
  | add a b ha hb | mul a b ha hb => simp only [rename,SineTerm.valid,Expr.valid,ha,hb]
  | sin a ha => simp only [rename,SineTerm.valid,Expr.valid,ha,rename_eval,map_zero,Prod.fst_zero]

def lift : Pad.Term n → Expr (2+n)
  | .base a => rename n a
  | .extra i => .mul (.const (-10)) (.coord ((label n).symm (.inr i)))

theorem lift_code (a : Pad.Term n) : (lift a).code = a.code := by
  cases a with
  | base a => exact rename_code n a
  | extra i => rfl

theorem lift_eval (a : Pad.Term n) (x : V (2+n)) :
    (lift a).eval x = a.eval (blocks n x) := by
  cases a with
  | base a => exact rename_eval a x
  | extra i =>
    change ((-10:ℤ):ℝ) * (blocks n x).2 i = -10 * (blocks n x).2 i
    norm_num

theorem lift_valid (a : Pad.Term n) : (lift a).valid ↔ a.valid := by
  cases a with
  | base a => exact rename_valid n a
  | extra i => simp [lift,Expr.valid,Pad.Term.valid]

theorem to_system {F : ℕ → Net.Pt × Extra n → Net.Pt × Extra n}
    (h : Pad.EscapeData F) :
    ∃ p : ℕ → System (2+n), Primrec (fun e => code (p e)) ∧
      ∀ e, (∀ j, (p e j).valid) ∧ field (p e) = transport (F e) := by
  choose t ht hs using h.code
  let p (e : ℕ) (j : Fin (2+n)) := lift (t (label n j) e)
  have hp : Primrec (fun e => code (p e)) := by
    apply code_pr
    intro j
    exact (ht (label n j)).of_eq fun e => (lift_code _).symm
  refine ⟨p,hp,fun e => ⟨fun j => (lift_valid _).mpr (hs _ e).1,?_⟩⟩
  funext x j
  simp only [field,p,lift_eval,(hs _ e).2,transport,Function.comp_apply,component_blocks_symm]

def Promised (n e : ℕ) :=
  ∃ p : System n, code p = e ∧ (∀ j, (p j).valid) ∧ EscapePromises (field p)

theorem reductions (n : ℕ) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, Promised (2+n) (g e) ∧
      (Stable (2+n) (g e) ↔ Index.Total e) := by
  obtain ⟨F,h⟩ := Pad.gas_dimensions n
  obtain ⟨p,hp,he⟩ := to_system h
  refine ⟨_,hp,fun e => ?_⟩
  have hh : EscapePromises (field (p e)) := (he e).2.symm ▸ escape_transport h e
  refine ⟨⟨p e,rfl,(he e).1,hh⟩,?_⟩
  rw [stable_code _ ((hh.sole _).mpr rfl),(he e).2,transport_gas,h.gas]

theorem gas_hard (n : ℕ) : Hard PiTwo (Promised (2+n)) (Stable (2+n)) := by
  obtain ⟨g,hg,he⟩ := reductions n
  intro Q hQ
  obtain ⟨f,hf,hr⟩ := Index.total_complete.2 Q hQ
  exact ⟨g ∘ f,hg.to_comp.comp hf,fun i => ⟨(he _).1,(hr i).trans (he _).2.symm⟩⟩

theorem gas_complete (n : ℕ) : Index.Complete PiTwo (Stable (2+n)) := by
  refine ⟨gas_upper _,fun Q hQ => ?_⟩
  obtain ⟨f,hf,he⟩ := gas_hard n Q hQ
  exact ⟨f,hf,fun e => (he e).2⟩

theorem gas_dimensions (n : ℕ) (hn : 2 ≤ n) :
    Index.Complete PiTwo (Stable n) ∧
    Upper PiTwo (Promised n) (Stable n) ∧ Hard PiTwo (Promised n) (Stable n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨gas_complete m,⟨_,gas_upper _,fun _ _ => Iff.rfl⟩,gas_hard m⟩

end Plane.Euler.Cube.SineCode
