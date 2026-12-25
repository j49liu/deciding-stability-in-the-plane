import Plane.OscJet
import Plane.CrossFamily
import Plane.Index

/-!
# The fixed oscillator family

A single exponent works uniformly over all indices. It can be increased
to prescribe any common finite order of the Taylor expansion.
-/

open Set Filter Topology
open Plane.Evolution Rates Rates.Universal

namespace Plane.Oscillator

noncomputable def restoringForce (H : ℕ → ℝ → ℝ) (N e : ℕ) :=
  force (score (H e)) N

/-- The exponent and all scalar formulas are chosen before the
evolutions representing the ODEs. -/
structure Family (k : ℕ) (H : ℕ → ℝ → ℝ) (N : ℕ) : Prop where
  crossing : Cross.Classified U H
  positive : 0 < N
  order : k ≤ 2*N
  growth : ∃ d : ℕ, d ≤ 2*N ∧ ∀ e, ∃ C, Growth (score (H e)) C d

theorem exists_family (k : ℕ) : ∃ H N, Family k H N := by
  obtain ⟨H,h⟩ := Cross.classified_exists enumerable
  obtain ⟨d,hd⟩ := data_growth h.toData
  exact ⟨H,d+k+1,h,by omega,by omega,d,by omega,hd⟩

namespace Family

variable {k N : ℕ} {H : ℕ → ℝ → ℝ} (s : Family k H N)
include s

theorem restoring (e : ℕ) : Restoring (restoringForce H N e) :=
  force_restoring (score_continuous (s.crossing.smooth e).continuous) N

theorem entire (e : ℕ) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ ∀ x : ℝ, A x = restoringForce H N e x := by
  obtain ⟨F,hF,h⟩ := s.crossing.analytic e
  exact force_entire hF h N

theorem jet (e : ℕ) {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (restoringForce H N e) 0 =
      iteratedDeriv j (fun x => x * damping x) 0 :=
  force_jet (s.crossing.smooth e) (hj.trans s.order)

theorem linear (e : ℕ) : HasDerivAt (restoringForce H N e) 1 0 := by
  obtain ⟨_,_,hg⟩ := s.growth
  obtain ⟨_,hh⟩ := hg e
  exact force_deriv_zero (hh.diff 0) s.positive

theorem model (e : ℕ) {f : Evolution ℂ}
    (hf : f.Solves (field (restoringForce H N e))) :
    Model f (restoringForce H N e) := by
  have hp : PartialModel f (restoringForce H N e) 1 :=
    model_of_solves (Or.inl rfl) (by simpa using hf)
  exact hp.toModel (s.restoring e)

theorem complete_reverse (e : ℕ) {b : Evolution ℂ}
    (hb : b.Solves (fun z => -field (restoringForce H N e) z)) : b.ForwardComplete := by
  have hp : PartialModel b (restoringForce H N e) (-1) :=
    model_of_solves (Or.inr rfl) (by simpa using hb)
  exact hp.complete (s.restoring e)

theorem gas_iff (e : ℕ) {f : Evolution ℂ}
    (hf : f.Solves (field (restoringForce H N e))) : f.GAS ↔ ¬ Index.FiniteSection e := by
  have hm := s.model e hf
  constructor
  · intro hg hfin
    obtain ⟨R,hR⟩ := s.crossing.tail e hfin
    have ht : ∀ᶠ t in atTop, 2 < H e t :=
      (eventually_ge_atTop R).mono fun t ht => hR _ (ht.trans (le_abs_self t))
    exact hm.finite_case (s.crossing.smooth e).continuous ht hg
  · intro hfin
    have hinf : Set.Infinite {n | U e n} := hfin
    obtain ⟨d,hd,hg⟩ := s.growth
    obtain ⟨_,hg⟩ := hg e
    apply hm.infinite_case hg hd
    intro B
    obtain ⟨n,hn⟩ := exists_nat_gt B
    obtain ⟨m,hm,hlt⟩ := hinf.exists_gt n
    obtain ⟨t,ht,he⟩ := s.crossing.large e m hm
    exact ⟨t,(hn.trans ((Nat.cast_lt.mpr hlt).trans ht)).le,he⟩

theorem properties (e : ℕ) {f : Evolution ℂ}
    (hf : f.Solves (field (restoringForce H N e))) :
    f.ForwardComplete ∧ f.LS ∧ f.Acyclic ∧
    (∀ z, divergence (field (restoringForce H N e)) z < 0) ∧
    (f.GAS ↔ ¬ Index.FiniteSection e) := by
  have hm := s.model e hf
  exact ⟨hm.complete, hm.stable (s.restoring e), hm.acyclic (s.restoring e),
    field_divergence_neg _, s.gas_iff e hf⟩

theorem classification (f : ℕ → Evolution ℂ)
    (hf : ∀ e, (f e).Solves (field (restoringForce H N e))) :
    Index.Complete Scalar.PiTwo (fun e => (f e).GAS) := by
  have heq : (fun e => (f e).GAS) = (fun e => ¬ Index.FiniteSection e) :=
    funext fun e => propext (s.gas_iff e (hf e))
  rw [heq]
  exact Index.infinite_complete

end Family
end Plane.Oscillator
