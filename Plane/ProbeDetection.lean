import Plane.ProbeCheck
import Plane.ProbeExit
import Plane.CycleUpper

/-! # Semidecision of periodic orbit certificates from point evaluations -/
namespace Plane.Probe
open Euler Euler.Net Scalar Window

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

theorem System.detection (s : System (fun e _ => D e) f F) :
    ∃ A, Enumerable A ∧ ∀ e, D e → ∀ n, A e n ↔ Cycle.Detected (f e) (F e) (target n) := by
  have he : Primrec (fun z : (ℕ × ℕ) × Tuple => z.1.1) := Primrec.fst.comp .fst
  have hs : System (UnitDomain (fun z : (ℕ × ℕ) × Tuple => D z.1.1))
      (fun z => f z.1.1) (fun z => F z.1.1) := (s.precomp he).weaken (fun _ _ h => h.1)
  obtain ⟨A,hA,h⟩ := (check_test hs .snd (Primrec.snd.comp .fst)).compact
  refine ⟨fun e n => ∃ c, A ((e,n),c),enum_exists (P := fun z c => A (z,c)) hA,?_⟩
  intro e hd n
  rw [Window.detected_iff]
  exact exists_congr (fun c => h ((e,n),c) hd)

theorem System.small (s : System (fun e _ => D e) f F) :
    ∃ A, Enumerable A ∧ ∀ e, D e → ∀ n, A e n ↔ Cycle.CycleTest (f e) (F e) n := by
  obtain ⟨A,hA,h⟩ := s.detection
  refine ⟨fun e n => A e (n+1),pre hA (Primrec.fst.pair (Primrec.succ.comp .snd)),?_⟩
  intro e hd n
  simpa only [Cycle.CycleTest,target_succ] using h e hd (n+1)

theorem System.any (s : System (fun e _ => D e) f F) :
    ∃ A, REPred A ∧ ∀ e, D e → (A e ↔ Cycle.Detected (f e) (F e) Set.univ) := by
  obtain ⟨A,hA,h⟩ := s.detection
  refine ⟨fun e => A e 0,pre hA (Primrec.id.pair (.const 0)),?_⟩
  intro e hd
  simpa only [target_zero] using h e hd 0

theorem System.solves (s : System (fun e _ => D e) f F) (e : ℕ) (he : D e) :
    (f e).Solves (F e) := by
  obtain ⟨_,_,_,h⟩ := s
  exact (h e 0 he).2

theorem System.continuous (s : System (fun e _ => D e) f F) (e : ℕ) (he : D e) :
    Continuous (F e) := by
  obtain ⟨_,_,_,h⟩ := s
  have hv := (h e 0 he).1
  have hc : Continuous (pointField (F e)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨R,hR⟩ := exists_nat_gt ‖x‖
    obtain ⟨M,hM⟩ := hv.get R
    have hl := hv.bounds _ _ hM
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨min 1 (ε/(M+1)),lt_min one_pos (by positivity),fun y hy => ?_⟩
    obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
    rw [dist_eq_norm] at hy₁ hy₂ ⊢
    have hy' : ‖y‖ ≤ (R:ℝ)+1 := by
      have h := norm_add_le (y-x) x
      rw [sub_add_cancel] at h
      exact h.trans ((add_le_add hy₁.le hR.le).trans_eq (add_comm ..))
    exact (hl.lip y x hy' (by linarith)).trans_lt (by
      rw [lt_div_iff₀ (by positivity)] at hy₂
      linarith [norm_nonneg (y-x)])
  simpa [Function.comp_def] using Escape.coords.symm.continuous.comp
    (hc.comp Escape.coords.continuous)

end Plane.Probe
