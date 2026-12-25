import Plane.OscODE
import Plane.OscPolynomial
import Plane.OscMaximal

/-!
# The oscillator proposition

The proof first isolates the local flow theorem, then instantiates it
with the maximal evolution constructed from Picard–Lindelöf. The final
statement has no flow-existence hypotheses.
-/

namespace Plane.Oscillator

/-- Local flow existence, continuous dependence, uniqueness and bounded
continuation, represented by a partial evolution. -/
def LocalFlowTheorem : Prop :=
  ∀ F : ℂ → ℂ, ContDiff ℝ 1 F → F 0 = 0 → ∃ f : Evolution ℂ, f.Solves F

/-- The formula for the restoring force and its exponent can be chosen
for any prescribed finite jet. Completeness holds for both signs of
time and the classification uses the integral-curve definition of GAS. -/
theorem oscillator (hflow : LocalFlowTheorem) (k : ℕ) :
    ∃ (H : ℕ → ℝ → ℝ) (N : ℕ) (A : ℕ → ℝ → ℝ),
      Family k H N ∧ A = restoringForce H N ∧
      (∀ e, Restoring (A e)) ∧
      (∀ e, HasDerivAt (A e) 1 0) ∧
      (∀ e, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ x : ℝ, G x = A e x) ∧
      (∀ e j, j ≤ k → iteratedDeriv j (A e) 0 = iteratedDeriv j (fun x => x*damping x) 0) ∧
      (∀ e z, divergence (field (A e)) z = -damping z.re) ∧
      (∀ e, ∃ f b : Evolution ℂ,
        f.Solves (field (A e)) ∧ b.Solves (fun z => -field (A e) z) ∧
        f.ForwardComplete ∧ b.ForwardComplete ∧ f.LS ∧ f.Acyclic ∧
        (f.GAS ↔ ¬ Index.FiniteSection e)) ∧
      Index.Complete Scalar.PiTwo (fun e => ODE.GAS (field (A e))) := by
  obtain ⟨H,N,s⟩ := exists_family k
  let A := restoringForce H N
  have hreg (e : ℕ) : ContDiff ℝ 1 (field (A e)) :=
    field_smooth ((force_smooth (s.crossing.smooth e) N).of_le le_top)
  have hzero (e : ℕ) : field (A e) 0 = 0 := (field_sole (s.restoring e) 0).mpr rfl
  choose f hf using fun e => hflow _ (hreg e) (hzero e)
  refine ⟨H,N,A,s,rfl,s.restoring,s.linear,s.entire,fun e _ => s.jet e,
    fun _ => field_divergence _,?_,s.ode_classification f hf⟩
  intro e
  obtain ⟨b,hb⟩ := hflow (fun z => -field (A e) z) (hreg e).neg (by simp [hzero e])
  obtain ⟨hc,hl,ha,_,hg⟩ := s.properties e (hf e)
  exact ⟨f e,b,hf e,hb,hc,s.complete_reverse e hb,hl,ha,hg⟩


/-- Even a convergent computable sequence of binary predictions would
place this index set in the second existential class. -/
theorem Family.not_sigma {k N : ℕ} {H : ℕ → ℝ → ℝ} (s : Family k H N)
    (f : ℕ → Evolution ℂ)
    (hf : ∀ e, (f e).Solves (field (restoringForce H N e))) :
    ¬ Scalar.SigmaTwo (fun e => ODE.GAS (field (restoringForce H N e))) := by
  obtain ⟨p,hp,he⟩ := (s.ode_classification f hf).2 Index.Total Index.total_complete.1
  exact fun h => Index.total_not_sigma (Rates.Separation.sigmaTwo_comp h hp he)

theorem Family.undecidable {k N : ℕ} {H : ℕ → ℝ → ℝ} (s : Family k H N)
    (f : ℕ → Evolution ℂ)
    (hf : ∀ e, (f e).Solves (field (restoringForce H N e))) :
    ¬ ComputablePred (fun e => ODE.GAS (field (restoringForce H N e))) :=
  fun h => s.not_sigma f hf (Rates.Separation.re_sigmaTwo h.to_re)

theorem localFlowTheorem : LocalFlowTheorem :=
  fun _ hf hz => ⟨LocalFlow.evolution hf hz,LocalFlow.evolution_solves hf hz⟩

theorem Family.reverse_pair {k N : ℕ} {H : ℕ → ℝ → ℝ} (s : Family k H N) (e : ℕ) :
    ∃ f b : Evolution ℂ,
      f.Solves (field (restoringForce H N e)) ∧
      b.Solves (fun z => -field (restoringForce H N e) z) ∧
      f.Reverses b ∧ f.ForwardComplete ∧ b.ForwardComplete ∧ f.LS ∧ f.Acyclic ∧
      (f.GAS ↔ ¬ Index.FiniteSection e) := by
  let F := field (restoringForce H N e)
  have hreg : ContDiff ℝ 1 F :=
    field_smooth ((force_smooth (s.crossing.smooth e) N).of_le le_top)
  have hz : F 0 = 0 := (field_sole (s.restoring e) 0).mpr rfl
  have hneg : (-F) 0 = 0 := by simp [hz]
  have hf := LocalFlow.evolution_solves hreg hz
  have hb := LocalFlow.evolution_solves (show ContDiff ℝ 1 (-F) from hreg.neg) hneg
  obtain ⟨hc,hl,ha,_,hg⟩ := s.properties e hf
  exact ⟨_,_,hf,hb,LocalFlow.reverses hreg hz,hc,s.complete_reverse e hb,hl,ha,hg⟩

/-- The oscillator proposition including the arithmetic classification
and the existence of complete forward and backward evolutions. -/
theorem oscillator_unconditional (k : ℕ) :
    ∃ (H : ℕ → ℝ → ℝ) (N : ℕ) (A : ℕ → ℝ → ℝ),
      Family k H N ∧ A = restoringForce H N ∧
      (∀ e, Restoring (A e)) ∧
      (∀ e, HasDerivAt (A e) 1 0) ∧
      (∀ e, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ x : ℝ, G x = A e x) ∧
      (∀ e j, j ≤ k → iteratedDeriv j (A e) 0 = iteratedDeriv j (fun x => x*damping x) 0) ∧
      (∀ e z, divergence (field (A e)) z = -damping z.re) ∧
      (∀ e, ∃ f b : Evolution ℂ,
        f.Solves (field (A e)) ∧ b.Solves (fun z => -field (A e) z) ∧
        f.Reverses b ∧ f.ForwardComplete ∧ b.ForwardComplete ∧ f.LS ∧ f.Acyclic ∧
        (f.GAS ↔ ¬ Index.FiniteSection e)) ∧
      Index.Complete Scalar.PiTwo (fun e => ODE.GAS (field (A e))) ∧
      ¬ ComputablePred (fun e => ODE.GAS (field (A e))) := by
  obtain ⟨H,N,A,s,rfl,hr,hl,he,hj,hd,_,hg⟩ := oscillator localFlowTheorem k
  choose f b hf hb _ using s.reverse_pair
  exact ⟨H,N,_,s,rfl,hr,hl,he,hj,hd,s.reverse_pair,hg,s.undecidable f hf⟩

end Plane.Oscillator
