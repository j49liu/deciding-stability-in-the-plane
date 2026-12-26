import Plane.ChainIdealBasis
import Plane.ReturnImplicit
import Plane.ChainIdealEq
import Plane.ChainIdealREWitness

/-! # Finite monic relations among iterated chain expressions -/
noncomputable section
namespace Plane.Chain
open Euler

def «prefix» (d : Poly → Poly) (p : Poly) (m : ℕ) : List Poly :=
  (List.range m).map (fun i => d^[i] p)

def Monic (e : ℕ) (d : Poly → Poly) (p : Poly) (m : ℕ) (C : List Poly) :=
  Equal e (d^[m] p ++ combo («prefix» d p m) C) []

/-- Finite generation of the ideal of iterates gives a monic relation.
The coefficient list represents the negative of the iterate of order `m`. -/
theorem monic (e : ℕ) (d : Poly → Poly) (p : Poly) : ∃ m C, Monic e d p m C := by
  let u (i : ℕ) := form e (d^[i] p)
  obtain ⟨m, hm⟩ := Return.Indicial.prefix_contains u
  have hs : Set.range (fun i : Fin m => u i) ⊆ family e («prefix» d p m) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨d^[i.val] p, List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩, rfl⟩
  have hp : u m ∈ Submodule.span (RingOf e) (family e («prefix» d p m)) :=
    (Ideal.span_mono hs) (hm m)
  obtain ⟨C, hC⟩ := combination e («prefix» d p m) (-(u m)) (Submodule.neg_mem _ hp)
  refine ⟨m, C, ?_⟩
  intro v
  rw [value_append, ← hC v, map_neg]
  unfold u
  rw [specialize_form, add_neg_cancel]
  rfl

variable {α : Type} [Primcodable α] {e m : α → ℕ} {p : α → Poly}
  {C : α → List Poly} {d : α → Poly → Poly}

theorem prefix_pr (hd : Primrec₂ d) (hp : Primrec p) (hm : Primrec m) :
    Primrec (fun i => «prefix» (d i) (p i) (m i)) :=
  Primrec.list_map (g := fun a i => (d a)^[i] (p a)) (Primrec.list_range.comp hm)
    (Primrec.nat_iterate (h := fun a => d a.1) .snd (hp.comp .fst)
      (hd.comp (Primrec.fst.comp .fst) .snd).to₂).to₂

theorem monic_re (he : Primrec e) (hd : Primrec₂ d) (hp : Primrec p)
    (hm : Primrec m) (hc : Primrec C) :
    REPred (fun i => Monic (e i) (d i) (p i) (m i) (C i)) := by
  have hq := Primrec.nat_iterate hm hp hd
  have hl := combo_pr.comp (prefix_pr hd hp hm) hc
  have hr := Euler.pre equal_re (he.pair ((Primrec.list_append.comp hq hl).pair (.const [])))
  exact hr

end Plane.Chain
