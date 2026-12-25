import Plane.Table

/-! # Exact Taylor data for entire functions -/
noncomputable section
namespace Plane.Jet
open Scalar.Numeric
variable {α β : Type} [Primcodable α] [Primcodable β]

abbrev Fn := ℂ → ℂ
abbrev jet (f : Fn) (n : ℕ) := iteratedDeriv n f 0

theorem smooth {f : Fn} (h : Differentiable ℂ f) {n : WithTop ℕ∞} : ContDiff ℂ n f :=
  h.differentiableOn.analyticOnNhd isOpen_univ |>.contDiff

structure Known (F : α → Fn) : Prop where
  entire : ∀ a, Differentiable ℂ (F a)
  data : Exact fun p : α × ℕ => jet (F p.1) p.2

namespace Known
variable {F G : α → Fn}

theorem coeff (h : Known F) : Exact fun p : α × ℕ =>
    (p.2.factorial:ℂ)⁻¹ * iteratedDeriv p.2 (F p.1) 0 :=
  (Exact.nat (Taylor.factorial_pr.comp .snd)).inv.mul h.data

theorem comp (h : Known F) {u : β → α} (hu : Primrec u) : Known fun b => F (u b) :=
  ⟨fun _ => h.entire _, h.data.comp ((hu.comp .fst).pair .snd)⟩

theorem const {x : α → ℂ} (h : Exact x) : Known fun a _ => x a := by
  refine ⟨fun _ => differentiable_const _,?_⟩
  simp only [jet,iteratedDeriv_const]
  exact Exact.branch (Primrec.eq.comp .snd (.const 0)) (h.comp .fst) Exact.zero

theorem one : Known (fun _ : α => fun _ => (1:ℂ)) := const Exact.one
theorem zero : Known (fun _ : α => fun _ => (0:ℂ)) := const Exact.zero

theorem mono {m : α → ℕ} (h : Primrec m) : Known fun a z => z^m a := by
  refine ⟨fun _ => by fun_prop,?_⟩
  simp only [jet,iteratedDeriv_fun_pow_zero]
  exact Exact.nat (Primrec.ite (Primrec.eq.comp .snd (h.comp .fst))
    (Taylor.factorial_pr.comp (h.comp .fst)) (.const 0))

theorem add (h : Known F) (k : Known G) : Known (fun a z => F a z + G a z) := by
  refine ⟨fun a => (h.entire a).add (k.entire a),?_⟩
  change Exact fun p : α × ℕ => jet (F p.1 + G p.1) p.2
  simp only [jet,iteratedDeriv_add (smooth (h.entire _)).contDiffAt
    (smooth (k.entire _)).contDiffAt]
  exact h.data.add k.data

theorem mul (h : Known F) (k : Known G) : Known (fun a z => F a z * G a z) := by
  refine ⟨fun a => (h.entire a).mul (k.entire a),?_⟩
  change Exact fun p : α × ℕ => jet (F p.1 * G p.1) p.2
  simp only [jet,iteratedDeriv_mul (smooth (h.entire _)).contDiffAt
    (smooth (k.entire _)).contDiffAt]
  refine Exact.sum (Primrec.succ.comp .snd) ?_
  have ha : Primrec (fun p : (α × ℕ) × ℕ => p.1.1) := Primrec.fst.comp .fst
  have hn : Primrec (fun p : (α × ℕ) × ℕ => p.1.2) := Primrec.snd.comp .fst
  exact ((Exact.nat (choose.comp hn .snd)).mul (h.data.comp (ha.pair .snd))).mul
    (k.data.comp (ha.pair (Primrec.nat_sub.comp hn .snd)))

theorem neg (h : Known F) : Known (fun a z => -F a z) := by
  simpa using ((const (Exact.one (α := α)).neg).mul h)

theorem scale (h : Known F) {c : α → ℂ} (hc : Exact c) :
    Known (fun a z => F a (c a * z)) := by
  refine ⟨fun a => (h.entire a).comp (differentiable_const _ |>.mul differentiable_id),?_⟩
  simp only [jet,iteratedDeriv_comp_const_mul (smooth (h.entire _)),mul_zero]
  exact ((hc.comp .fst).pow .snd).mul h.data

theorem branch {P : α → Prop} [DecidablePred P]
    (hp : PrimrecPred P) (h : Known F) (k : Known G) :
    Known (fun a z => if P a then F a z else G a z) := by
  refine ⟨fun a => ?_,?_⟩
  · by_cases ha : P a
    · simpa [ha] using h.entire a
    · simpa [ha] using k.entire a
  have e (p : α × ℕ) :
      jet (fun z => if P p.1 then F p.1 z else G p.1 z) p.2 =
        if P p.1 then jet (F p.1) p.2 else jet (G p.1) p.2 := by by_cases hp' : P p.1 <;> simp [hp']
  simp only [e]
  exact Exact.branch (hp.comp .fst) h.data k.data

end Known
end Plane.Jet
