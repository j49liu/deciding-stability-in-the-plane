import Rates.Separation

/- Adapted from the scalar formalizations, Scalar.BasinUpper and Scalar.FixedFamilies. -/
namespace Plane.Index
open Scalar Rates Rates.Universal
/-- Projection of an enumerable predicate along one natural coordinate. -/
theorem project_enumerable {α : Type} [Primcodable α] {P : α → ℕ → Prop}
    (h : REPred (fun a : α × ℕ => P a.1 a.2)) : REPred fun x => ∃ n, P x n := by
  obtain ⟨b,hb,he⟩ := bounded_matrix h
  let T (x : α) (m : ℕ) := Machine.BoundedTrace (b (x,m.unpair.1)) m.unpair.2
  have ht : PrimrecRel T := Machine.boundedTrace_primrecRel.comp
    (hb.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd)))
    ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd)
  apply (exists_re (P := T) (PrimrecPred.computablePred ht)).of_eq
  intro x
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m.unpair.1, (he _).mpr (Machine.boundedTrace_sound hm)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := (Machine.predicate_iff_exists_bound _).mp ((he (x,n)).mp hn)
    exact ⟨Nat.pair n k, by simpa [T] using hk⟩

/-- Completeness on all natural parameters, without a promise on their codes. -/
def Complete (C : (ℕ → Prop) → Prop) (p : ℕ → Prop) : Prop :=
  C p ∧ ∀ q, C q → q ≤₀ p

def FiniteSection (e : ℕ) := Set.Finite {n | U e n}
def EmptySection (e : ℕ) := ∀ n, ¬ U e n

private theorem re_comp {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Primrec f) :
    REPred (fun x => p (f x)) := Partrec.comp hp hf.to_comp

theorem finite_upper : SigmaTwo FiniteSection := by
  let R (a : ℕ × ℕ) (k : ℕ) := U a.1 (a.2+1+k)
  have h : REPred (fun a : (ℕ × ℕ) × ℕ => R a.1 a.2) := by
    have hpr : Primrec (fun a : (ℕ × ℕ) × ℕ => (a.1.1,a.1.2+1+a.2)) :=
      (Primrec.fst.comp .fst).pair
        (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp .fst)) .snd)
    have hr : REPred (fun a : ℕ × ℕ => U a.1 a.2) := enumerable
    have hh := re_comp hr hpr
    exact hh
  refine ⟨fun e m => ∃ k, R (e,m) k, project_enumerable (P := R) h, ?_⟩
  intro e
  constructor
  · intro hf
    obtain ⟨m,hm⟩ := Set.Finite.bddAbove hf
    refine ⟨m,?_⟩
    rintro ⟨k,hk⟩
    have : m+1+k ≤ m := hm hk
    omega
  · rintro ⟨m,h⟩
    apply (Set.finite_Iic m).subset
    intro n hn
    by_contra he
    have hmn : m+1 ≤ n := Nat.lt_of_not_ge he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact h ⟨k,hn⟩

theorem finite_complete : Complete SigmaTwo FiniteSection := by
  refine ⟨finite_upper,?_⟩
  intro p hp
  obtain ⟨R,hR,h⟩ := finite_sections hp
  obtain ⟨f,hf,he⟩ := universal hR
  refine ⟨f,hf.to_comp,fun e => ?_⟩
  have eq : R e = U (f e) := funext fun n => propext (he e n)
  simpa only [eq,FiniteSection] using h e

theorem infinite_complete : Complete PiTwo (fun e => ¬ FiniteSection e) := by
  refine ⟨?_,?_⟩
  · simpa [PiTwo] using finite_upper
  · intro p hp
    obtain ⟨f,hf,he⟩ := finite_complete.2 (fun e => ¬ p e) hp
    exact ⟨f,hf,fun e => by simpa using not_congr (he e)⟩

def Total (e : ℕ) := ∀ n, U e n

theorem pi_all {R : ℕ → ℕ → Prop} (h : Enumerable R) :
    PiTwo fun e => ∀ n, R e n := ⟨R,h,fun _ => not_forall⟩

theorem all_of_pi {P : ℕ → Prop} (h : PiTwo P) :
    ∃ R, Enumerable R ∧ ∀ e, P e ↔ ∀ n, R e n := by
  obtain ⟨R,hR,he⟩ := h
  exact ⟨R,hR,fun e => by simpa only [not_not,not_exists] using not_congr (he e)⟩

theorem total_complete : Complete PiTwo Total := by
  refine ⟨pi_all enumerable, fun P hP => ?_⟩
  obtain ⟨R,hR,he⟩ := all_of_pi hP
  obtain ⟨f,hf,hr⟩ := universal hR
  exact ⟨f,hf.to_comp,fun e => by simp [Total,he,hr]⟩

theorem total_not_sigma : ¬ SigmaTwo Total := by
  obtain ⟨P,hP,hn⟩ := Separation.piTwo_separation
  obtain ⟨f,hf,he⟩ := total_complete.2 P hP
  exact fun h => hn (Separation.sigmaTwo_comp h hf he)

theorem total_undecidable : ¬ ComputablePred Total :=
  fun h => total_not_sigma (Separation.re_sigmaTwo h.to_re)

def Difference (P : ℕ → Prop) : Prop :=
  ∃ Q R, PiTwo Q ∧ SigmaTwo R ∧ ∀ e, P e ↔ Q e ∧ R e

def Both (e : ℕ) := Total e.unpair.1 ∧ FiniteSection e.unpair.2

theorem pre_pi {P : ℕ → Prop} (hp : PiTwo P) {f : ℕ → ℕ} (hf : Computable f) :
    PiTwo fun e => P (f e) :=
  Separation.sigmaTwo_comp hp hf (fun _ => Iff.rfl)

/-- The independent inputs of Appendix C. -/
theorem both_complete : Complete Difference Both := by
  refine ⟨⟨_,_,pre_pi total_complete.1 (Computable.fst.comp Computable.unpair),
    Separation.sigmaTwo_comp (p := fun e => FiniteSection e.unpair.2) finite_upper
      (Computable.snd.comp Computable.unpair) (fun _ => Iff.rfl), fun _ => Iff.rfl⟩,?_⟩
  rintro P ⟨Q,R,hQ,hR,hP⟩
  obtain ⟨f,hf,he⟩ := total_complete.2 Q hQ
  obtain ⟨g,hg,hg'⟩ := finite_complete.2 R hR
  exact ⟨fun e => Nat.pair (f e) (g e), Primrec₂.natPair.to_comp.comp hf hg,
    fun e => by simp only [Both,Nat.unpair_pair,hP,he,hg']⟩

end Plane.Index
