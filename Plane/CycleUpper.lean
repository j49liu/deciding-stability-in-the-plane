import Plane.CycleStability
import Plane.Upper
import Plane.ProbeEither

/-! # Relative upper bounds from enumeration of the compact tests -/

namespace Plane.Cycle
open Evolution Scalar

private theorem union_pi {E H : ℕ → ℕ → Prop} (he : Enumerable E) (hh : Enumerable H) :
    PiTwo fun i => (∀ n, E i n) ∨ (∀ n, H i n) := by
  let W (i k : ℕ) := E i k.unpair.1 ∨ H i k.unpair.2
  have hw : Enumerable W := by
    have he' : Enumerable (fun i k => E i k.unpair.1) :=
      Partrec.comp he (Computable.fst.pair (Computable.fst.comp (Computable.unpair.comp .snd)))
    have hh' : Enumerable (fun i k => H i k.unpair.2) :=
      Partrec.comp hh (Computable.fst.pair (Computable.snd.comp (Computable.unpair.comp .snd)))
    exact Euler.either he' hh'
  have heq : (fun i => (∀ n, E i n) ∨ (∀ n, H i n)) = (fun i => ∀ n, W i n) := by
    funext i
    apply propext
    constructor
    · rintro (h|h) n
      · exact .inl (h _)
      · exact .inr (h _)
    · intro h
      by_cases ha : ∀ n, E i n
      · exact .inl ha
      obtain ⟨k,hk⟩ := not_forall.mp ha
      exact .inr fun n => by simpa [W,hk] using h (Nat.pair k n)
  rw [heq]
  exact Index.pi_all hw

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}
  {E H : ℕ → ℕ → Prop}

theorem local_upper
    (hc : ∀ e, D e → Continuous (F e))
    (hd : ∀ e, D e → (f e).Solves (F e))
    (hr : ∀ e, D e → (f e).Reverses (b e))
    (hi : ∀ e, D e → Isolated (F e))
    (hp : ∀ e, D e → SmallHyperbolic (f e) (F e))
    (he : Enumerable E) (hh : Enumerable H)
    (hE : ∀ e, D e → ∀ n, E e n ↔ ExitTest (b e) n)
    (hH : ∀ e, D e → ∀ n, H e n ↔ CycleTest (f e) (F e) n) :
    Upper PiTwo D (fun e => (f e).LS) ∧ Upper Index.Difference D (fun e => (f e).LAS) := by
  have hdiff : Index.Difference (fun e => (∀ n, E e n) ∧ ¬ (∀ n, H e n)) :=
    ⟨_,_,Index.pi_all he,show SigmaTwo (fun e => ¬ ∀ n, H e n) from Index.pi_all hh,fun _ => Iff.rfl⟩
  refine ⟨⟨_,union_pi he hh,fun e h => ?_⟩,⟨_,hdiff,fun e h => ?_⟩⟩
  · simp only [hE e h,hH e h]
    exact (local_iff (hc e h) (hd e h) (hr e h) (hi e h) (hp e h)).1.symm
  · simp only [hE e h,hH e h]
    exact (local_iff (hc e h) (hd e h) (hr e h) (hi e h) (hp e h)).2.symm

theorem acyclic_upper
    (hc : ∀ e, D e → Continuous (F e))
    (hd : ∀ e, D e → (f e).Solves (F e))
    (hr : ∀ e, D e → (f e).Reverses (b e))
    (hi : ∀ e, D e → Isolated (F e))
    (hp : ∀ e, D e → ¬ (f e).SmallCycles)
    (he : Enumerable E)
    (hE : ∀ e, D e → ∀ n, E e n ↔ ExitTest (b e) n) :
    Upper PiTwo D (fun e => (f e).LS) ∧ Upper PiTwo D (fun e => (f e).LAS) := by
  have ht (e : ℕ) (h : D e) := acyclic_local (hc e h) (hd e h) (hr e h) (hi e h) (hp e h)
  refine ⟨⟨_,Index.pi_all he,fun e h => ?_⟩,⟨_,Index.pi_all he,fun e h => ?_⟩⟩
  · simp only [hE e h,(ht e h).1,(ht e h).2]
  · simp only [hE e h,(ht e h).2]

theorem global_upper {A : ℕ → Prop}
    (hc : ∀ e, D e → Continuous (F e))
    (hd : ∀ e, D e → (f e).Solves (F e))
    (hr : ∀ e, D e → (f e).Reverses (b e))
    (hz : ∀ e, D e → ∀ z, z ≠ 0 → F e z ≠ 0)
    (hs : ∀ e, D e → (f e).LS)
    (hb : ∀ e, D e → ∀ x, ∃ R, ∀ t ≥ 0, (f e).live x t → ‖(f e).run x t‖ ≤ R)
    (hp : ∀ e, D e → ∀ x, x ≠ 0 → (f e).Returns x → Hyperbolic (f e) (F e) x)
    (ha : REPred A) (hA : ∀ e, D e → (A e ↔ Detected (f e) (F e) Set.univ)) :
    Upper (fun p => REPred (fun i => ¬ p i)) D (fun e => (f e).GAS) := by
  refine ⟨fun i => ¬ A i,ha.of_eq (fun _ => not_not.symm),fun e h => ?_⟩
  change ¬ A e ↔ (f e).GAS
  rw [hA e h]
  exact (gas_iff (hc e h) (hd e h) (hr e h) (hz e h) (hs e h) (hb e h) (hp e h)).symm

end Plane.Cycle
