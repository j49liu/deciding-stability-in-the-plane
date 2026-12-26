import Plane.PadStability
import Plane.ApproxDamp

/-! # Arithmetic and sine data for a padded family -/
noncomputable section
namespace Plane.Pad
open Euler.Net Approx

abbrev Axis (n : ℕ) := Fin 2 ⊕ Fin n

def split {n : ℕ} (x : Axis n → ℝ) : Pt × Extra n :=
  (x ∘ Sum.inl,x ∘ Sum.inr)

def component {n : ℕ} (i : Axis n) (x : Pt × Extra n) : ℝ := Sum.elim x.1 x.2 i

private theorem rename {f : ℕ → Pt → ℝ} (hf : Sine f) (n : ℕ) :
    Sine (fun e (x : Axis n → ℝ) => f e (x ∘ Sum.inl)) := by
  induction hf with
  | const z => exact .const z
  | param => exact .param
  | coord i => exact .coord (Sum.inl (β := Fin n) i)
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig
  | sin _ hz ih => exact ih.sin hz

theorem sine (n : ℕ) {F : ℕ → Pt → Pt} (hf : ∀ i, Sine (fun e z => F e z i)) (i : Axis n) :
    Sine (fun e x => component i (field n (F e) (split x))) := by
  cases i with
  | inl i => exact rename (hf i) n
  | inr i =>
    change Sine (fun _ (x : Axis n → ℝ) => (-10:ℝ) * x (.inr i))
    simpa using (Sine.const (-10)).mul (Sine.coord (Sum.inr (α := Fin 2) i))

/-- Use the same tree codes on the first two coordinates. An extra
coordinate has a single multiplication node. -/
inductive Term (n : ℕ)
| base (t : SineTerm)
| extra (i : Fin n)

namespace Term
variable {n : ℕ}

def eval : Term n → Pt × Extra n → ℝ
  | base t, x => t.eval x.1
  | extra i, x => -10 * x.2 i

def valid : Term n → Prop
  | base t => t.valid
  | extra _ => True

def code : Term n → ℕ
  | base t => t.code
  | extra i => Nat.pair 3 (Nat.pair (SineTerm.const (-10)).code (Nat.pair 1 (2 + i.val)))

end Term

theorem formula_codes (n : ℕ) {F : ℕ → Pt → Pt} (hf : ∀ i, Sine (fun e z => F e z i))
    (i : Axis n) :
    ∃ t : ℕ → Term n, Primrec (fun e => (t e).code) ∧
      ∀ e, (t e).valid ∧ (t e).eval = fun z => component i (field n (F e) z) := by
  cases i with
  | inl i =>
    obtain ⟨t,hp,ht⟩ := (hf i).specialize
    exact ⟨fun e => .base (t e),hp,fun e => ⟨(ht e).1,
      funext fun x => congrFun (ht e).2 x.1⟩⟩
  | inr i => exact ⟨fun _ => .extra i,.const _,fun _ => ⟨trivial,rfl⟩⟩

private theorem whole : Weight (fun _ => Set.univ) (fun _ _ => 0) :=
  ⟨fun _ _ _ => le_rfl⟩

private theorem tubes {f : ℕ → Pt → ℝ} (hf : Sine f) :
    Tube (fun _ => Set.univ) (fun _ _ => 0) f := by
  induction hf with
  | const z => exact .const whole _
  | param => exact .param whole
  | coord i => exact .coord whole _
  | add _ _ ih ig => exact ih.add whole ig
  | mul _ _ ih ig => exact ih.mul whole ig
  | sin _ _ ih => exact ih.sin whole

theorem sine_bounds {f : ℕ → Pt → ℝ} (hf : Sine f) : Bounds f := by
  obtain ⟨k,g,hg,hd⟩ := (tubes hf).disk whole
  apply cauchy whole (fun e => (hf.analytic e).contDiff)
    (fun _ _ hp => (hp (Set.mem_univ _)).elim) k (fun c => scale (fun _ _ => 0) c ^ k)
  · intro c hc
    refine ⟨g c.1,Filter.Eventually.of_forall fun x => (hg _ _).symm,?_,fun w hw => ?_⟩
    · exact pow_pos (lt_of_lt_of_le (by norm_num) (whole.large c hc)) _
    exact ⟨(hd c hc w hw).1,(hd c hc w hw).2.2⟩
  obtain ⟨B,hB,hb⟩ := Approx.decay k
  have hp : Primrec₂ (fun x n : ℕ => x^n) :=
    Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)
  have ha : Primrec (fun u : ℕ × ℕ × ℕ => (2 + u.1 + u.2.1)^k) :=
    hp.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (.const 2) .fst)
      (Primrec.fst.comp .snd)) (.const k)
  refine ⟨_,Primrec.nat_mul.comp hB ha,fun c _ n => ?_⟩
  rw [Nat.cast_mul]
  apply mul_le_mul _ (by simp [scale]) (by unfold scale; positivity) (by positivity)
  refine (le_mul_of_one_le_right (by unfold scale; positivity)
    (Real.one_le_exp (show (0:ℝ) ≤ 1-0 by norm_num))).trans ?_
  exact hb _ _ n 0 le_rfl

theorem sine_uniform {f : ℕ → Pt → ℝ} (hf : Sine f) : Uniform f :=
  tabulate (sine_bounds hf) (sine_values hf)

end Plane.Pad
