import Scalar.PenaltyGrowth

/-!
# The integer and sine language of the planar escape construction

A fixed formula may use the input parameter in arithmetic operations only.
Each argument of sine vanishes at the origin, also for nested sines.
-/

noncomputable section
namespace Plane

/-- Formulas with a natural parameter and arbitrary finite real coordinates. -/
inductive Sine {ι : Type} : (ℕ → (ι → ℝ) → ℝ) → Prop where
  | const (z : ℤ) : Sine (fun _ _ => (z : ℝ))
  | param : Sine (fun e _ => (e : ℝ))
  | coord (i : ι) : Sine (fun _ X => X i)
  | add {f g} (hf : Sine f) (hg : Sine g) : Sine (fun e X => f e X + g e X)
  | mul {f g} (hf : Sine f) (hg : Sine g) : Sine (fun e X => f e X * g e X)
  | sin {f : (ι → ℝ) → ℝ} (hf : Sine (fun _ => f)) (hz : f 0 = 0) :
      Sine (fun _ X => Real.sin (f X))

namespace Sine
variable {ι : Type} {f g : ℕ → (ι → ℝ) → ℝ}

theorem cast (n : ℕ) : Sine (fun _ (_ : ι → ℝ) => (n : ℝ)) := by
  simpa using const (ι := ι) n

theorem neg (h : Sine f) : Sine (fun e X => -f e X) := by
  simpa using (const (-1)).mul h

theorem sub (hf : Sine f) (hg : Sine g) : Sine (fun e X => f e X - g e X) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem pow (h : Sine f) (n : ℕ) : Sine (fun e X => f e X ^ n) := by
  induction n with
  | zero => simpa using const (ι := ι) 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem sum {α : Type} (s : Finset α) {F : α → ℕ → (ι → ℝ) → ℝ}
    (h : ∀ i ∈ s, Sine (F i)) : Sine (fun e X => ∑ i ∈ s, F i e X) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (ι := ι) 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem ring (h : Sine f) : Scalar.SineRing f := by
  induction h with
  | const => exact .const _
  | param => exact .param
  | coord => exact .coord _
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | sin _ _ h => exact h.sin

variable [Fintype ι]

theorem analytic (h : Sine f) (e : ℕ) : AnalyticOnNhd ℝ (f e) Set.univ :=
  h.ring.analytic e

theorem growth (h : Sine f) : ∃ C, 0 < C ∧ ∃ d, Scalar.PolyLip f C d :=
  h.ring.polynomial_lipschitz

theorem entire (h : Sine f) (e : ℕ) :
    ∃ F : (ι → ℂ) → ℂ, Differentiable ℂ F ∧
      ∀ X : ι → ℝ, F (fun i => (X i : ℂ)) = (f e X : ℂ) := by
  induction h with
  | const z => exact ⟨fun _ => ((z : ℝ) : ℂ), differentiable_const _, fun _ => rfl⟩
  | param => exact ⟨fun _ => ((e : ℝ) : ℂ), differentiable_const _, fun _ => rfl⟩
  | coord i => exact ⟨fun Z => Z i, differentiable_apply i, fun _ => rfl⟩
  | add _ _ h k =>
    obtain ⟨F,hF,hf⟩ := h
    obtain ⟨G,hG,hg⟩ := k
    exact ⟨F + G, hF.add hG, fun X => by simp [hf,hg]⟩
  | mul _ _ h k =>
    obtain ⟨F,hF,hf⟩ := h
    obtain ⟨G,hG,hg⟩ := k
    exact ⟨F * G, hF.mul hG, fun X => by simp [hf,hg]⟩
  | sin _ _ h =>
    obtain ⟨F,hF,hf⟩ := h
    exact ⟨fun Z => Complex.sin (F Z), hF.csin, fun X => by simp [hf]⟩

end Sine

/-- Plane coordinates are indexed by Fin 2. The natural parameter is
specialized to an integer constant before encoding a formula. -/
inductive SineTerm
  | const (n : ℤ)
  | coord (i : Fin 2)
  | add (a b : SineTerm)
  | mul (a b : SineTerm)
  | sin (a : SineTerm)

namespace SineTerm

def eval : SineTerm → (Fin 2 → ℝ) → ℝ
  | .const z, _ => z
  | .coord i, X => X i
  | .add a b, X => a.eval X + b.eval X
  | .mul a b, X => a.eval X * b.eval X
  | .sin a, X => Real.sin (a.eval X)

def valid : SineTerm → Prop
  | .const _ | .coord _ => True
  | .add a b | .mul a b => a.valid ∧ b.valid
  | .sin a => a.valid ∧ a.eval 0 = 0

def code : SineTerm → ℕ
  | .const z => Nat.pair 0 (Encodable.encode z)
  | .coord i => Nat.pair 1 i.val
  | .add a b => Nat.pair 2 (Nat.pair a.code b.code)
  | .mul a b => Nat.pair 3 (Nat.pair a.code b.code)
  | .sin a => Nat.pair 4 a.code

theorem code_injective : Function.Injective code := by
  intro a
  induction a <;> intro b <;> cases b <;>
    simp [code, Nat.pair_eq_pair, Encodable.encode_injective.eq_iff, Fin.val_inj] <;> aesop

end SineTerm

theorem Sine.specialize {f : ℕ → (Fin 2 → ℝ) → ℝ} (h : Sine f) :
    ∃ t : ℕ → SineTerm, Primrec (fun e => (t e).code) ∧
      ∀ e, (t e).valid ∧ (t e).eval = f e := by
  induction h with
  | const z => exact ⟨fun _ => .const z, .const _, fun _ => ⟨trivial, rfl⟩⟩
  | param =>
    refine ⟨fun e => .const (e : ℤ), Primrec₂.natPair.comp (.const 0)
      (Primrec.nat_mul.comp (.const 2) (.id)), fun e => ⟨trivial, ?_⟩⟩
    funext X
    simp [SineTerm.eval]
  | coord i => exact ⟨fun _ => .coord i, .const _, fun _ => ⟨trivial, rfl⟩⟩
  | add _ _ h k =>
    obtain ⟨a,ha,ea⟩ := h
    obtain ⟨b,hb,eb⟩ := k
    exact ⟨fun e => .add (a e) (b e),
      Primrec₂.natPair.comp (.const 2) (Primrec₂.natPair.comp ha hb), fun e =>
      ⟨⟨(ea e).1, (eb e).1⟩, funext fun X => by simp [SineTerm.eval, (ea e).2, (eb e).2]⟩⟩
  | mul _ _ h k =>
    obtain ⟨a,ha,ea⟩ := h
    obtain ⟨b,hb,eb⟩ := k
    exact ⟨fun e => .mul (a e) (b e),
      Primrec₂.natPair.comp (.const 3) (Primrec₂.natPair.comp ha hb), fun e =>
      ⟨⟨(ea e).1, (eb e).1⟩, funext fun X => by simp [SineTerm.eval, (ea e).2, (eb e).2]⟩⟩
  | sin _ hz h =>
    obtain ⟨a,_,ea⟩ := h
    exact ⟨fun _ => .sin (a 0), .const _, fun _ =>
      ⟨⟨(ea 0).1, by rw [(ea 0).2]; exact hz⟩,
        funext fun X => by simp [SineTerm.eval, (ea 0).2]⟩⟩

end Plane
