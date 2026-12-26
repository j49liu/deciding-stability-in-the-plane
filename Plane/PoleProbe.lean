import Plane.PoleProbeBounds
import Plane.PoleDecision
import Plane.ProbeDetection

/-! # Negative polynomial GAS certificates when a crossing cycle exists -/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational
open Euler Euler.Net LocalFlow

def flow (e : ℕ) := original (degree e) (coeff e)

theorem raw_oracle : ∃ o, ∀ e, Accurate o e (pointField (polynomial e)) := by
  obtain ⟨V,hV,h⟩ := codes.raw_program
  have hb : Primrec (fun p : ℕ × ℕ × ℕ => codes.ceiling p.1 p.2.1) :=
    codes.ceiling_pr.comp .fst (Primrec.fst.comp .snd)
  have hv : Primrec (fun p : ℕ × ℕ × ℕ × ℕ => V (p.1,p.2.2.1)) :=
    hV.comp (Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp .snd)))
  let o : Oracle := ⟨fun e R M => codes.ceiling e R = M,fun e _ i j => V (e,i) = j,
    (Primrec.eq.comp hb (Primrec.snd.comp .snd)).computablePred.to_re,
    (Primrec.eq.comp hv (Primrec.snd.comp (Primrec.snd.comp .snd))).computablePred.to_re⟩
  refine ⟨o,fun e => ⟨fun R => ⟨_,rfl⟩,?_,fun d _ i => ⟨_,rfl⟩,?_⟩⟩
  · rintro R M (he : codes.ceiling e R = M)
    rw [← he]
    exact codes.raw_bound e R
  · rintro d hd i j (he : V (e,i) = j)
    change ‖pt j - pointField (codes.rawField e) (pt i)‖ ≤ _
    rw [← he,h,sub_self,norm_zero]
    positivity

theorem probe : Probe.System (fun _ _ => True) flow polynomial := by
  obtain ⟨o,h⟩ := raw_oracle
  exact ⟨o,id,Primrec.id,fun e _ _ =>
    ⟨h e,evolution_solves (raw_regular _ _) (raw_zero _ _)⟩⟩

def Crossing (e : ℕ) := periodic e →
  ∃ x, polynomial e x ≠ 0 ∧ Cycle.SignChanging (flow e) (polynomial e) x

/-- The same enumerable rejection predicate works at every degree.
A detected cycle rules out GAS even without the promise. -/
theorem crossing_certificates :
    ∃ A, REPred A ∧ (∀ e, A e → ¬ gas e) ∧ ∀ e, Crossing e → (¬ gas e → A e) := by
  obtain ⟨P,hP,hp⟩ := two_pole.2.2.2
  obtain ⟨Q,hQ,hq⟩ := Probe.System.any (D := fun _ => True) probe
  have hd (e : ℕ) : (flow e).Solves (polynomial e) :=
    evolution_solves (raw_regular _ _) (raw_zero _ _)
  refine ⟨_,either hP hQ,?_,?_⟩
  · rintro e (h|h)
    · exact (hp e).mpr (.inl h)
    · obtain ⟨x,hx,hr,_⟩ := ((hq e trivial).mp h).sound (hd e)
      exact fun hg => hg.acyclic x hx hr
  · intro e hc hn
    rcases (hp e).mp hn with h|h
    · exact .inl h
    obtain ⟨x,hx,hs⟩ := hc h
    have h₀ : x ≠ 0 := fun he => hx (he.symm ▸ raw_zero (degree e) (coeff e))
    exact .inr ((hq e trivial).mpr (hs.detect (raw_regular _ _).continuous
      (hd e) h₀ isOpen_univ (fun _ _ => trivial)))

theorem hyperbolic_certificates :
    ∃ A, REPred A ∧ ∀ e, (∀ x, polynomial e x ≠ 0 → (flow e).Returns x →
      Cycle.Hyperbolic (flow e) (polynomial e) x) → (A e ↔ ¬ gas e) := by
  obtain ⟨A,hA,ha,hc⟩ := crossing_certificates
  refine ⟨A,hA,fun e hp => ⟨ha e,hc e ?_⟩⟩
  rintro ⟨x,hx,hr⟩
  exact ⟨x,hx,(hp x hx hr).changing⟩

end Plane.Evolution.PolynomialChart.Rational
