import Plane.MeshRE

namespace Plane.Euler
open Scalar

variable {α : Type} [Primcodable α]

theorem either {P Q : α → Prop} (hp : REPred P) (hq : REPred Q) :
    REPred fun x => P x ∨ Q x := by
  open Machine in
    obtain ⟨f,hf,h₁⟩ := bounded_matrix hp
    obtain ⟨g,hg,h₂⟩ := bounded_matrix hq
    let R (a : α) (n : ℕ) := BoundedTrace (f a) n ∨ BoundedTrace (g a) n
    have h : PrimrecPred (fun a : α × ℕ => R a.1 a.2) :=
      (boundedTrace_primrecRel.comp (hf.comp .fst) .snd).or
        (boundedTrace_primrecRel.comp (hg.comp .fst) .snd)
    refine (exists_re (P := R) h.computablePred).of_eq fun x => ?_
    rw [h₁,h₂,predicate_iff_exists_bound,predicate_iff_exists_bound]
    exact exists_or

end Plane.Euler
