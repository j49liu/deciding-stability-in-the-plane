import Plane.AngularLocal

/-! # The angular upper bounds with a point oracle -/

namespace Plane.Angular
open Scalar Numeric Euler Euler.Net Probe
open Probe.Exit (Ratio number)

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

theorem small_re (s : System (fun e _ => D e) f F)
    (ha : ∀ e, D e → Spiral.Angular (pointField (F e))) (outer : Bool) :
    ∃ W, Enumerable W ∧ ∀ e, D e → ∀ n, W e n ↔ Small (pointFlow (f e)) outer n := by
  obtain ⟨A,hA,h⟩ := signs s ha outer
  let W (e n : ℕ) := ∃ q : Ratio, number q < 1/((n:ℝ)+1) ∧ A (e,q)
  refine ⟨W,?_,fun e he n => by simp only [W,Small,h e he]⟩
  unfold Enumerable W
  apply enum_exists
  have hx := Primrec.fst (α := ℕ × ℕ) (β := Ratio)
  have hy := Primrec.snd (α := ℕ × ℕ) (β := Ratio)
  refine both ?_ (Euler.pre hA ((Primrec.fst.comp hx).pair hy))
  have hq := rat_pr.comp (Primrec.fst.comp hy) (Primrec.snd.comp hy)
  have hn := rat_pr.comp (.const 1) (Primrec.succ.comp (Primrec.snd.comp hx))
  exact (ltQ_pr.comp hq hn).computablePred.to_re.of_eq fun _ => by simp [number,ltQ_iff]

theorem local_upper (s : System (fun e _ => D e) f F)
    (ha : ∀ e, D e → Spiral.Angular (pointField (F e)))
    (hr : ∀ e, D e → (f e).Reverses (b e)) (hh : ∀ e, D e → Hyper (f e)) :
    Upper PiTwo D (fun e => (f e).LS) ∧ Upper SigmaTwo D (fun e => (f e).LAS) := by
  obtain ⟨L,hl,hl'⟩ := small_re s ha false
  obtain ⟨R,hR,hR'⟩ := small_re s ha true
  obtain ⟨_,_,_,hf⟩ := s
  have ht (e) (he : D e) := local_iff (ha e he) (hf e 0 he).2 (hr e he) (hh e he)
  refine ⟨⟨_,Index.pi_all hl,fun e he => ?_⟩,
    ⟨fun e => ¬ ∀ n, R e n,Index.pi_all hR,fun e he => ?_⟩⟩
  · simp only [hl' e he,(ht e he).1]
  · simp only [hR' e he,(ht e he).2]

end Plane.Angular
