import Plane.CubeUpper
import Plane.NetSineValues

/-! # Finite sine expressions on the cube

The component tags agree with the planar term codes. A fold computes
every node with smaller code before computing the requested node.
-/
noncomputable section
namespace Plane.Euler.Cube.SineCode

inductive Expr (n : ℕ)
  | const (z : ℤ)
  | coord (i : Fin n)
  | add (a b : Expr n)
  | mul (a b : Expr n)
  | sin (a : Expr n)

variable {n : ℕ}

namespace Expr

def eval : Expr n → V n → ℝ
  | .const z, _ => z
  | .coord i, x => x i
  | .add a b, x => a.eval x + b.eval x
  | .mul a b, x => a.eval x * b.eval x
  | .sin a, x => Real.sin (a.eval x)

def valid : Expr n → Prop
  | .const _ | .coord _ => True
  | .add a b | .mul a b => a.valid ∧ b.valid
  | .sin a => a.valid ∧ a.eval 0 = 0

def code : Expr n → ℕ
  | .const z => Nat.pair 0 (Encodable.encode z)
  | .coord i => Nat.pair 1 i.val
  | .add a b => Nat.pair 2 (Nat.pair a.code b.code)
  | .mul a b => Nat.pair 3 (Nat.pair a.code b.code)
  | .sin a => Nat.pair 4 a.code

theorem code_injective : Function.Injective (code (n := n)) := by
  intro a
  induction a <;> intro b <;> cases b <;>
    simp [code,Nat.pair_eq_pair,Encodable.encode_injective.eq_iff,Fin.val_inj] <;> aesop

theorem smooth (a : Expr n) : ContDiff ℝ ⊤ a.eval := by
  induction a with
  | const z => exact contDiff_const
  | coord i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g
  | sin _ h => exact h.sin

end Expr

abbrev System (n : ℕ) := Fin n → Expr n

def field (p : System n) (x : V n) (j : Fin n) := (p j).eval x

def code (p : System n) :=
  @Encodable.encode (Fin n → ℕ) Primcodable.toEncodable (fun j => (p j).code)

def read (n e : ℕ) : Fin n → ℕ :=
  (@Encodable.decode (Fin n → ℕ) Primcodable.toEncodable e).getD 0

theorem read_pr (n : ℕ) : Primrec (read n) :=
  Primrec.option_getD.comp .decode (.const _)

@[simp] theorem read_code (p : System n) : read n (code p) = (fun j => (p j).code) := by
  rw [read,code,@Encodable.encodek (Fin n → ℕ) Primcodable.toEncodable]
  rfl

theorem code_injective : Function.Injective (code (n := n)) := by
  intro p q h
  have he := congrArg (read n) h
  rw [read_code,read_code] at he
  exact funext fun i => Expr.code_injective (congrFun he i)

theorem code_pr {α : Type} [Primcodable α] {p : α → System n}
    (hp : ∀ j, Primrec (fun a => (p a j).code)) : Primrec (fun a => code (p a)) := by
  have hh : Primrec₂ (fun j a => (p a j).code) := Primrec.fin_curry₁.mpr hp
  exact Primrec.encode.comp (Primrec.fin_curry.mpr hh.swap)

theorem smooth (p : System n) : ContDiff ℝ ⊤ (field p) :=
  contDiff_pi.mpr fun j => (p j).smooth

structure Rules (α β : Type) where
  const : ℕ → β
  coord : α → ℕ → β
  add : β → β → β
  mul : β → β → β
  sin : α → β → β

namespace Rules

variable {α β : Type} (r : Rules α β) [Inhabited β]

def step (a : α) (s : ℕ × List β) : β :=
  let tag := s.1.unpair.1
  let k := s.1.unpair.2
  let u := s.2.getD k.unpair.1 default
  let v := s.2.getD k.unpair.2 default
  if tag = 0 then r.const k else
  if tag = 1 then r.coord a k else
  if tag = 2 then r.add u v else
  if tag = 3 then r.mul u v else
  r.sin a (s.2.getD k default)

def table (a : α) (m : ℕ) : List β :=
  Nat.rec (motive := fun _ => List β) [] (fun k t => t ++ [r.step a (k,t)]) m

def run (a : α) (k : ℕ) := r.step a (k,r.table a k)

theorem next (a : α) (k : ℕ) : r.table a (k+1) = r.table a k ++ [r.run a k] := rfl

theorem length (a : α) (k : ℕ) : (r.table a k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [next,ih]

theorem lookup (a : α) {i k : ℕ} (h : i < k) :
    (r.table a k).getD i default = r.run a i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [next]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    · exact (List.getD_append _ _ _ _ (by rwa [length])).trans (ih h)
    simp [List.getD_eq_getElem?_getD,length]

@[simp] theorem run_const (a : α) (z : ℤ) :
    r.run a (Expr.const (n := n) z).code = r.const (Encodable.encode z) := by
  simp [run,step,Expr.code]

@[simp] theorem run_coord (a : α) (i : Fin n) :
    r.run a (Expr.coord i).code = r.coord a i.val := by
  simp [run,step,Expr.code]
@[simp] theorem run_add (a : α) (x y : Expr n) :
    r.run a (x.add y).code = r.add (r.run a x.code) (r.run a y.code) := by
  have hu := Nat.add_le_pair 2 (Nat.pair x.code y.code)
  have hv := Nat.add_le_pair x.code y.code
  conv_lhs => rw [run,step,Expr.code]
  simp only [Nat.unpair_pair]
  rw [r.lookup a (i := x.code) (by omega),r.lookup a (i := y.code) (by omega)]
  simp

@[simp] theorem run_mul (a : α) (x y : Expr n) :
    r.run a (x.mul y).code = r.mul (r.run a x.code) (r.run a y.code) := by
  have hu := Nat.add_le_pair 3 (Nat.pair x.code y.code)
  have hv := Nat.add_le_pair x.code y.code
  conv_lhs => rw [run,step,Expr.code]
  simp only [Nat.unpair_pair]
  rw [r.lookup a (i := x.code) (by omega),r.lookup a (i := y.code) (by omega)]
  simp

@[simp] theorem run_sin (a : α) (x : Expr n) :
    r.run a x.sin.code = r.sin a (r.run a x.code) := by
  have hu := Nat.add_le_pair 4 x.code
  conv_lhs => rw [run,step,Expr.code]
  simp only [Nat.unpair_pair]
  rw [r.lookup a (i := x.code) (by omega)]
  simp

variable [Primcodable α] [Primcodable β]

theorem prim (hc : Primrec r.const) (hi : Primrec₂ r.coord)
    (ha : Primrec₂ r.add) (hm : Primrec₂ r.mul) (hs : Primrec₂ r.sin) :
    Primrec₂ r.run := by
  have ht : Primrec₂ r.step := by
    have hu := Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd (α := α) (β := ℕ × List β)))
    have hn := Primrec.fst.comp hu
    have hk := Primrec.snd.comp hu
    have hl := Primrec.snd.comp (Primrec.snd (α := α) (β := ℕ × List β))
    have hx := (Primrec.list_getD default).comp hl (Primrec.fst.comp (Primrec.unpair.comp hk))
    have hy := (Primrec.list_getD default).comp hl (Primrec.snd.comp (Primrec.unpair.comp hk))
    exact (Primrec.ite (Primrec.eq.comp hn (.const 0)) (hc.comp hk)
      (Primrec.ite (Primrec.eq.comp hn (.const 1)) (hi.comp .fst hk)
      (Primrec.ite (Primrec.eq.comp hn (.const 2)) (ha.comp hx hy)
      (Primrec.ite (Primrec.eq.comp hn (.const 3)) (hm.comp hx hy)
        (hs.comp .fst ((Primrec.list_getD default).comp hl hk)))))).to₂
  have hb : Primrec₂ r.table := Primrec.nat_rec (g := fun a s => s.2 ++ [r.step a s])
    (.const []) (Primrec.list_append.comp (Primrec.snd.comp .snd)
      (Primrec.list_cons.comp (ht.comp .fst .snd) (.const []))).to₂
  exact (ht.comp .fst (Primrec.snd.pair (hb.comp .fst .snd))).to₂

end Rules
end Plane.Euler.Cube.SineCode
