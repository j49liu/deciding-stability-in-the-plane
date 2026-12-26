import Plane.FoliateDefs
import Plane.ChooseRayDisk
import Plane.CycleStability

/-!
# Reversing a germ with exact coefficient names

Both orientations use the original input index. Negation changes the
coefficient graph and preserves the isolation neighborhood.
-/
noncomputable section
namespace Plane
open Euler Euler.Net AlgebraicSeries
open Focal.Exact (algebraicNames Known)
open Escape (coords)
open Isolates (Graph Coeff)

theorem Resolve.Expansion.neg {A : Resolve.Jet} {F : Pt → Pt} (h : Resolve.Expansion A F) :
    Resolve.Expansion (-A) (-F) := by
  filter_upwards [h] with z hz
  exact hz.neg.congr_fun (fun p => by simp [term])

@[simp] theorem Isolates.isolated_neg (F : Pt → Pt) :
    Isolates.Isolated (-F) ↔ Isolates.Isolated F := by
  simp [Isolates.Isolated]

@[simp] theorem Cycle.isolated_neg (X : ℂ → ℂ) :
    Cycle.Isolated (-X) ↔ Cycle.Isolated X := by
  simp [Cycle.Isolated]

theorem Cycle.Isolated.neg {X : ℂ → ℂ} (hi : Cycle.Isolated X) : Cycle.Isolated (-X) :=
  (Cycle.isolated_neg X).mpr hi

theorem Isolates.Isolated.neg {F : Pt → Pt} (hi : Isolates.Isolated F) :
    Isolates.Isolated (-F) := (Isolates.isolated_neg F).mpr hi

theorem Cycle.Isolated.point {X : ℂ → ℂ} (hi : Cycle.Isolated X) (hz : X 0 = 0) :
    Isolates.Isolated (pointField X) := by
  obtain ⟨R,hr,hh⟩ := hi
  exact ChooseRay.isolated_coords (by simp [pointField,hz]) hr hh

namespace Foliate

theorem isolated_pointField (X : ℂ → ℂ) :
    Isolates.Isolated (pointField X) ↔ X 0 = 0 ∧ Cycle.Isolated X := by
  constructor
  · rintro ⟨hz,R,hr,hh⟩
    refine ⟨?_,R,hr,?_⟩
    · simpa [pointField] using hz
    intro z hn hb he
    have hx := hh (coords z) ((norm_coords _).trans_lt hb) (by simp [he])
    exact hn ((map_eq_zero_iff coords coords.injective).mp hx)
  · exact fun ⟨hz,hi⟩ => hi.point hz

def reverseGraph (g : Graph) : Graph := fun e i j y =>
  ∃ x, g e i j x ∧ vector y = -vector x

theorem reverseGraph_re {g : Graph} (hg : Isolates.Enumerable g) :
    Isolates.Enumerable (reverseGraph g) := by
  unfold Isolates.Enumerable at hg ⊢
  unfold reverseGraph
  apply enum_exists
  have hp := Primrec.fst (α := ℕ × ℕ × ℕ × Coeff) (β := Coeff)
  have ht := Primrec.snd.comp hp
  have hu := Primrec.snd.comp ht
  have hv := Primrec.snd.comp hu
  have hh := Euler.pre hg ((Primrec.fst.comp hp).pair
    ((Primrec.fst.comp ht).pair ((Primrec.fst.comp hu).pair .snd)))
  have h0 := (Known.code algebraicNames (Primrec.fst.comp hv)).eq_re
    (Known.code _ (Primrec.fst.comp .snd)).neg
  have h1 := (Known.code algebraicNames (Primrec.snd.comp hv)).eq_re
    (Known.code _ (Primrec.snd.comp .snd)).neg
  apply both hh
  apply (both h0 h1).of_eq
  intro x
  constructor
  · rintro ⟨h0,h1⟩
    funext k
    fin_cases k
    · exact h0
    · exact h1
  · exact fun h => ⟨congrFun h 0,congrFun h 1⟩

theorem reverse_coeff {g : Graph} {e : ℕ} {A : Resolve.Jet}
    (h : Coefficients g e A) : Coefficients (reverseGraph g) e (-A) := by
  constructor
  · intro i j
    obtain ⟨x,hx⟩ := h.get i j
    obtain ⟨f,_,hf⟩ := (Known.code algebraicNames (Primrec.id (α := ℕ))).neg
    refine ⟨(f x.1,f x.2),x,hx,?_⟩
    funext k
    fin_cases k
    · exact hf x.1
    · exact hf x.2
  · rintro i j y ⟨x,hx,hy⟩
    rw [hy,h.exactCoeff _ _ _ hx]
    rfl

theorem reverse {g : Graph} (hg : Isolates.Enumerable g) :
    ∃ v : Graph, Isolates.Enumerable v ∧
      ∀ {e A F}, Coefficients g e A → Resolve.Expansion A F →
        Coefficients v e (-A) ∧ Resolve.Expansion (-A) (-F) :=
  ⟨reverseGraph g,reverseGraph_re hg,fun he hf => ⟨reverse_coeff he,hf.neg⟩⟩

theorem reverse_point {g : Graph} {e : ℕ} {A : Resolve.Jet} {X : ℂ → ℂ}
    (he : Coefficients g e A) (hf : Resolve.Expansion A (pointField X)) :
    Coefficients (reverseGraph g) e (-A) ∧ Resolve.Expansion (-A) (pointField (-X)) :=
  ⟨reverse_coeff he,by rw [pointField_neg];exact hf.neg⟩

end Foliate
end Plane
