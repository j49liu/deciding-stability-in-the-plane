import Plane.ProbeComplex
import Plane.ProbeWindow

/-! # Strict pointwise observations on the arc and the return window -/
noncomputable section
namespace Plane.Probe.Window
open Euler.Net Scalar Numeric Plane.Cycle
open scoped ComplexConjugate

def target (n : ℕ) : Set ℂ := {z | (n:ℝ)*((n:ℝ)*‖z‖^2) < 1}

@[simp] theorem target_zero : target 0 = Set.univ := by ext; simp [target]

@[simp] theorem target_succ (n : ℕ) : target (n+1) = Metric.ball 0 (1/((n:ℝ)+1)) := by
  ext z
  simp only [target,Set.mem_ofPred_eq,mem_ball_zero_iff,Nat.cast_add,Nat.cast_one]
  rw [lt_div_iff₀ (by positivity)]
  have h := mul_nonneg (norm_nonneg z) (by positivity : 0 ≤ (n:ℝ)+1)
  constructor <;> intro hx <;> by_contra! hy
  · have hh := one_le_pow₀ hy (n := 2)
    nlinarith
  · have hh := mul_self_lt_mul_self h hx
    nlinarith

variable {α : Type} [Primcodable α] {d : Region α}
    {f : α → Evolution ℂ} {F : α → ℂ → ℂ}
    {l : α → Pt → Line} {v : α → Pt → ℝ} {n : α → ℕ}

def LineKnown (d : Region α) (l : α → Pt → Line) :=
  K d (fun a x => (l a x).1) ∧ K d (fun a x => (l a x).2)

variable (hs : System d f F) (hl : LineKnown d l)
    (hv : Known d v) (ht : ∀ a x, d a x → 0 ≤ v a x)
include hs hl hv ht

theorem along_test (hn : Primrec n) :
    Tested d (fun a x => Along (f a) (target (n a)) (l a x) (v a x)) := by
  obtain ⟨ht,hz⟩ := hs.run hl.1 hv ht
  refine ht.guard ?_
  have h := Known.const (D := fun a x => d a x ∧ (f a).live (l a x).1 (v a x))
    (natQ_pr.comp hn)
  simp only [nat_val] at h
  exact (h.mul (h.mul hz.normSq)).lt Known.one

theorem normal_test :
    Tested d (fun a x => Normal (f a) (F a) (l a x) (v a x)) := by
  obtain ⟨ht,hz⟩ := hs.run hl.1 hv ht
  have hF := (hs.weaken (D' := fun a x => d a x ∧ (f a).live (l a x).1 (v a x))
    (fun _ _ hh => hh.1)).value hz
  exact ht.guard (hF.mul (hl.2.weaken (fun _ _ hh => hh.1)).conj).2.pos

theorem four_tests :
    Tested d (fun a x => Start (f a) (l a x) (v a x)) ∧
    Tested d (fun a x => Stop (f a) (l a x) (v a x)) ∧
    Tested d (fun a x => Left (f a) (l a x) (v a x)) ∧
    Tested d (fun a x => Right (f a) (l a x) (v a x)) := by
  obtain ⟨ht,hz⟩ := hs.run hl.1 hv ht
  have he := (hz.sub (hl.1.weaken (fun _ _ hh => hh.1))).mul
    (hl.2.weaken (fun _ _ hh => hh.1)).conj
  exact ⟨ht.guard (he.2.lt Known.zero),ht.guard he.2.pos,
    ht.guard ((he.2.ne Known.zero).or (he.1.lt Known.zero)),
    ht.guard ((he.2.ne Known.zero).or he.1.pos)⟩

end Plane.Probe.Window
