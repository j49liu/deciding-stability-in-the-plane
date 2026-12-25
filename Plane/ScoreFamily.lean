import Plane.ScoreGAS
import Plane.ScoreHeights

/-!
# The complete family with primitive recursive integer test disks

The universal c.e. relation is sampled on the labels n(j). Off those
labels every input is accepted. All initial points of the closed test
disk have the same outcome for a given parameter.
-/
noncomputable section
namespace Plane.Escape
open Heights Real Scalar Rates Universal Index Filter Topology

def Test (e l : ℕ) := ∀ j : ℕ, n j = l → U e j

theorem test_at (e j : ℕ) : Test e (n j) ↔ U e j :=
  ⟨fun h => h j rfl,fun h _ hi => (n_increases.injective hi).symm ▸ h⟩

theorem test_all (e : ℕ) : (∀ l, 1 ≤ l → Test e l) ↔ Total e :=
  ⟨fun h j => (test_at e j).mp (h _ (n_pos j)),fun h _ _ j _ => h j⟩

theorem sample_enumerable {A : ℕ → ℕ → Prop} (hA : Enumerable A) :
    Enumerable (fun e l => ∀ j : ℕ, n j = l → A e j) := by
  obtain ⟨d,hd,he⟩ := bounded_matrix (show REPred (fun p : ℕ × ℕ => A p.1 p.2) from hA)
  let P (p : ℕ × ℕ) (s : ℕ) :=
    (¬ ∃ j < p.2+1, n j = p.2) ∨
    (n s.unpair.1 = p.2 ∧ Machine.BoundedTrace (d (p.1,s.unpair.1)) s.unpair.2)
  have hn : PrimrecRel (fun j l => n j = l) := Primrec.eq.comp (n_primrec.comp .fst) .snd
  have hp : PrimrecPred (fun p : (ℕ × ℕ) × ℕ => P p.1 p.2) := by
    have hu : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2.unpair) := Primrec.unpair.comp .snd
    have h₁ := Primrec.fst.comp hu
    have h₂ := Primrec.snd.comp hu
    have hl : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp .fst
    exact (hn.exists_lt.comp (Primrec.succ.comp hl) hl).not.or ((hn.comp h₁ hl).and
      (Machine.boundedTrace_primrecRel.comp
        (hd.comp ((Primrec.fst.comp .fst).pair h₁)) h₂))
  apply (exists_re (P := P) hp.computablePred).of_eq
  intro p
  constructor
  · rintro ⟨s,hs|⟨hs,ht⟩⟩ j hj
    · have hle : j ≤ n j := n_increases.id_le j
      exact (hs ⟨j,by omega,hj⟩).elim
    · have hj' := n_increases.injective (hj.trans hs.symm)
      subst j
      exact (he (p.1,s.unpair.1)).mpr (Machine.boundedTrace_sound ht)
  · intro h
    by_cases hn : ∃ j < p.2+1, n j = p.2
    · obtain ⟨j,_,hj⟩ := hn
      obtain ⟨k,hk⟩ := (Machine.predicate_iff_exists_bound _).mp ((he (p.1,j)).mp (h j hj))
      exact ⟨Nat.pair j k,Or.inr (by simpa using And.intro hj hk)⟩
    · exact ⟨0,Or.inl hn⟩

theorem test_enumerable : Enumerable Test := sample_enumerable (A := U) Universal.enumerable

/-- All assertions concern the same score and the same slowdown exponent.
Distances here use the sup norm, so the disks contain their Euclidean
counterparts with the same radii. -/
structure EscapeFamily (H : Formula) (M : ℕ) : Prop where
  score : BandScore Test H
  slow : ∀ e, SlowAnnuli (field M H e)
  formula : ∀ i, Sine (fun e z => field M H e z i)
  code : ∀ i, ∃ t : ℕ → SineTerm, Primrec (fun e => (t e).code) ∧
    ∀ e, (t e).valid ∧ (t e).eval = fun z => field M H e z i
  entire : ∀ e, ∃ F : (Fin 2 → ℂ) → Fin 2 → ℂ, Differentiable ℂ F ∧
    ∀ z : Pt, F (fun i => (z i : ℂ)) = fun i => (field M H e z i : ℂ)
  complete : ∀ e z, ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => field M H e)
  unique_zero : ∀ e z, field M H e z = 0 ↔ z = 0
  derivative : ∀ e, HasFDerivAt (field M H e) ((-10 : ℝ) • ContinuousLinearMap.id ℝ Pt) 0
  periodic : ∀ e (γ : ℝ → Pt) (T : ℝ), 0 < T → Function.Periodic γ T →
    IsIntegralCurve γ (fun _ => field M H e) → ∀ t, γ t = 0
  stable : ∀ e, ODE.LS (field M H e)
  dichotomy : ∀ e z γ, ODE.Solves (field M H e) z γ →
    Tendsto γ atTop (𝓝 0) ∨ Tendsto (fun t => ‖γ t‖) atTop atTop
  strip : ∀ e z, |z 0| ≤ 1/2 → ODE.Basin (field M H e) z
  disks : ∀ e j z γ, dist z ![24,(b j:ℝ)] ≤ 1/1000 → ODE.Solves (field M H e) z γ →
    (U e j → Tendsto γ atTop (𝓝 0)) ∧
      (¬ U e j → Tendsto (fun t => ‖γ t‖) atTop atTop)
  gas : ∀ e, ODE.GAS (field M H e) ↔ Total e
  complexity : Complete PiTwo (fun e => ODE.GAS (field M H e))
  undecidable : ¬ ComputablePred (fun e => ODE.GAS (field M H e))

theorem escape_theorem : ∃ H M, EscapeFamily H M := by
  obtain ⟨H,h⟩ := bandScore test_enumerable
  obtain ⟨M,hM⟩ := field_slow h
  have hg (e : ℕ) := (gas_iff h (hM e)).trans (test_all e)
  have he : (fun e => ODE.GAS (field M H e)) = Total :=
    funext fun e => propext (hg e)
  refine ⟨H,M,h,hM,field_sine h M,fun i => (field_sine h M i).specialize,
    entire h M, fun e => global_curve (locallyLipschitz h M e) (hM e),
    equilibrium_iff h M, jacobian h M, ?_,fun e => stable h (hM e),?_,?_,?_,
    hg,by rw [he]; exact total_complete,by rw [he]; exact total_undecidable⟩
  · intro e γ T hT hp hγ
    exact periodic_only_zero h M (e := e) hT hp (fun t i => hasDerivAt_pi.mp (hγ t) i)
  · intro e z γ hγ
    rcases dichotomy h hγ with hc|⟨_,_,_,hx,_⟩
    · exact Or.inl hc
    · exact Or.inr hx
  · intro e z hz
    obtain ⟨γ,hγ⟩ := forward_solves (locallyLipschitz h M e) (hM e) z
    exact ⟨γ,hγ,narrow_convergence h hγ hz⟩
  · intro e j z γ hz hγ
    simpa only [test_at] using disk_outcomes h (n_pos j) (height j) hz hγ

end Plane.Escape
