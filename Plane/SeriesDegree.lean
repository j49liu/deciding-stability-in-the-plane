import Plane.SeriesJump
import Plane.SeriesLocal
import Plane.SeriesSparse

/-!
# The local Turing degrees on the entire rational Taylor presentation

The domain and decoder are the ones used for global stability.
For either predicate every oracle giving correct answers on valid
indices computes universal halting. The converse algorithm is required
to halt only on valid indices.
-/
noncomputable section
namespace Plane.Euler.Net.Series
open Scalar Rates Classical
open Escape (coords)

def Satisfies (P : (ℂ → ℂ) → Prop) (e : ℕ) :=
  ∃ F, Accepts e (pointField F) ∧ P F

theorem Accepts.satisfies {e : ℕ} {F : ℂ → ℂ} (h : Accepts e (pointField F))
    (P : (ℂ → ℂ) → Prop) : Satisfies P e ↔ P F := by
  refine ⟨?_,fun hp => ⟨F,h,hp⟩⟩
  rintro ⟨G,hg,hp⟩
  have he : G = F := by
    funext z
    have hz := congrFun (hg.unique h) (coords z)
    simpa [pointField] using hz
  exact he ▸ hp

abbrev Local := Satisfies ODE.LS
abbrev Asymptotic := Satisfies ODE.LAS
abbrev Rotation := Satisfies Focal.Input.Linear

theorem rotation_valid (e : ℕ) (he : Rotation e) : Domain e := by
  obtain ⟨_,h,_⟩ := he
  exact ⟨_,h⟩

theorem rotation_hard :
    Hard (fun P => REPred fun e => ¬ P e) Rotation Local ∧ Hard REPred Rotation Asymptotic := by
  obtain ⟨l,hl,h⟩ := sparse_ls
  obtain ⟨a,ha,k⟩ := sparse_las
  constructor
  · intro Q hQ
    obtain ⟨f,hf,he⟩ := Machine.predicate_re_complete.2 hQ
    refine ⟨l ∘ f,hl.to_comp.comp hf,fun e => ⟨⟨_,(h _).1,(h _).2.1⟩,?_⟩⟩
    exact (not_not.symm.trans (not_congr (he e))).trans
      ((h (f e)).2.2.symm.trans ((h _).1.satisfies _).symm)
  intro Q hQ
  obtain ⟨f,hf,he⟩ := Machine.predicate_re_complete.2 hQ
  exact ⟨a ∘ f,ha.to_comp.comp hf,fun e => ⟨⟨_,(k _).1,(k _).2.1⟩,
    (he e).trans ((k (f e)).2.2.symm.trans ((k _).1.satisfies _).symm)⟩⟩

theorem rotation_upper :
    Upper (fun P => REPred fun e => ¬ P e) Rotation Local ∧
      Upper REPred Rotation Asymptotic := by
  obtain ⟨X,hX⟩ := local_representatives
  have h (e : ℕ) (he : Rotation e) := hX e (rotation_valid e he)
  obtain ⟨⟨R,hr,her⟩,⟨A,ha,hea⟩⟩ := local_strict h
    (fun e he => ((h e he).satisfies _).mp he)
  refine ⟨⟨fun e => ¬ R e,?_,fun e he => ?_⟩,
    ⟨A,ha,fun e he => (hea e he).trans ((h e he).satisfies _).symm⟩⟩
  · simpa only [not_not] using hr
  exact (not_congr (her e he)).trans (not_not.trans ((h e he).satisfies _).symm)

def HaltingDegree (P : ℕ → Prop) :=
  Search.HaltOn Domain P ∧ ∀ Q : ℕ → Prop, (∀ e, Domain e → (Q e ↔ P e)) →
    Search.Relative Machine.Predicate Q

private theorem transfer {P : (ℂ → ℂ) → Prop} {X : ℕ → ℂ → ℂ}
    (hx : ∀ e, Domain e → Accepts e (pointField (X e)))
    (h : Search.HaltOn Domain (fun i => P (X i))) : Search.HaltOn Domain (Satisfies P) := by
  apply Algorithm.of_eq h
  intro i _
  simp only [bit,(hx _ i.property).satisfies]

theorem degrees (hn : AlgebraicSeries.Nonaccumulation) :
    HaltingDegree Local ∧ HaltingDegree Asymptotic := by
  obtain ⟨X,hX⟩ := local_representatives
  obtain ⟨h,k⟩ := (local_predictions hX hn).halt
  refine ⟨⟨transfer hX h,?_⟩,⟨transfer hX k,?_⟩⟩
  · intro Q hQ
    obtain ⟨g,hg,he⟩ := rotation_hard.1 (fun e => ¬ Machine.Predicate e)
      (by simpa only [not_not] using Machine.predicate_re)
    have hp : Primrec (fun n : ℕ => if n = 1 then 0 else (1:ℕ)) :=
      Primrec.ite (Primrec.eq.comp .id (.const 1)) (.const 0) (.const 1)
    apply (((Algorithm.query (O := fun _ : Unit => bit Q)).comp (.base hg)).map hp).of_eq
    intro _ e
    have hh := (hQ _ (rotation_valid _ (he e).1)).trans (he e).2.symm
    by_cases h' : Machine.Predicate e <;> simp [hh,bit,h']
  intro Q hQ
  obtain ⟨g,hg,he⟩ := rotation_hard.2 _ Machine.predicate_re
  apply ((Algorithm.query (O := fun _ : Unit => bit Q)).comp (.base hg)).of_eq
  intro _ e
  have hh := (hQ _ (rotation_valid _ (he e).1)).trans (he e).2.symm
  simp only [bit,hh]

/-- All five classifications of Theorem 9.1 with one rational decoder. -/
def Classifications : Prop :=
  (HaltingDegree Local ∧ HaltingDegree Asymptotic) ∧
  (Upper (fun P => REPred fun e => ¬ P e) Rotation Local ∧
    Upper REPred Rotation Asymptotic) ∧
  (Hard (fun P => REPred fun e => ¬ P e) Rotation Local ∧ Hard REPred Rotation Asymptotic) ∧
  Upper PiTwo Domain Stable ∧ Hard PiTwo Domain Stable

theorem classifications (hn : AlgebraicSeries.Nonaccumulation) : Classifications :=
  ⟨degrees hn,rotation_upper,rotation_hard,gas_complete⟩

end Plane.Euler.Net.Series
