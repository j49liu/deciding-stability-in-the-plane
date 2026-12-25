import Plane.RayGraph

/-!
# Basin comparisons along horizontal and vertical rays

The assumption `ODE.LAS F` supplies a neighborhood of attraction.
For a locally Lipschitz field tangent to each axis, the maximal flow
and its bounded continuation property come from the local existence
theorem. They are not additional hypotheses.
-/

namespace Plane.Ray
open Evolution Set
variable {F : ℂ → ℂ} {a b c : ℝ}

def member (F : ℂ → ℂ) (a b : ℝ) : Prop := ODE.Basin F (⟨a,b⟩ : ℂ)

namespace Data
variable (h : Data F) (hs : ODE.LAS F)

noncomputable def flow (h : Data F) := LocalFlow.evolution_lip h.lip h.zero

theorem solves (h : Data F) : h.flow.Solves F :=
  LocalFlow.evolution_solves_lip h.lip h.zero

theorem realizes (h : Data F) : ODE.Realizes h.flow F :=
  LocalFlow.realizes_lip h.lip h.zero

include h hs

/-- At each positive height the basin on the positive ray is an initial interval. -/
theorem initial {x x' : ℝ} (hb : 0 < b) (hx : 0 < x) (hxx' : x ≤ x')
    (ha : member F x' b) : member F x b := by
  apply (h.realizes.basin _).mp
  exact h.left (w := ⟨x',b⟩) h.solves (h.realizes.las.mpr hs).2 hx hb hxx' rfl
    ((h.realizes.basin _).mpr ha)

/-- Inward or tangent on the chosen vertical segment gives upward
propagation of membership. -/
theorem up (ha : 0 < a) (hc : 0 < c) (hcb : c ≤ b)
    (hsign : ∀ y ∈ Icc c b, (F ⟨a,y⟩).re ≤ 0)
    (hm : member F a c) : member F a b := by
  let z : ℂ := ⟨a,b⟩
  have hx : 0 < z.re := ha
  have hy : 0 < z.im := hc.trans_le hcb
  have hb (t : ℝ) (ht : 0 ≤ t) (hl : h.flow.live z t)
      (hu : c ≤ (h.flow.run z t).im) : (h.flow.run z t).re ≤ a :=
    h.x_upper h.solves hl ht le_rfl fun _ hv =>
      hsign _ (h.heights h.solves hl hx hy hu hv)
  obtain ⟨t,ht,hl,he⟩ := h.bounded_crosses h.solves hx hc hcb hb
  apply (h.realizes.basin z).mp
  apply h.flow.attracted_of_entry ht hl
  exact h.left h.solves (h.realizes.las.mpr hs).2 (h.x_pos h.solves hl hx ht)
    (hc.trans_eq he.symm) (hb t ht hl he.ge) he ((h.realizes.basin _).mpr hm)

/-- Outward or tangent gives downward propagation of membership. -/
theorem down_segment (ha : 0 < a) (hc : 0 < c) (hcb : c ≤ b)
    (hsign : ∀ y ∈ Icc c b, 0 ≤ (F ⟨a,y⟩).re)
    (hm : member F a b) : member F a c := by
  let z : ℂ := ⟨a,b⟩
  have hx : 0 < z.re := ha
  have hy : 0 < z.im := hc.trans_le hcb
  have hat := (h.realizes.basin z).mpr hm
  obtain ⟨t,ht,hl,he⟩ := attracted_crosses hat hc hcb
  have hb : a ≤ (h.flow.run z t).re :=
    h.x_lower h.solves hl ht le_rfl fun _ hv =>
      hsign _ (h.heights h.solves hl hx hy he.ge hv)
  apply (h.realizes.basin _).mp
  exact h.left h.solves (h.realizes.las.mpr hs).2 ha hc hb he.symm (attracted_after hat ht)

theorem vertical_interval (ha : 0 < a) {s : Set ℝ} (hp : s ⊆ Ioi 0)
    (hi : OrdConnected s) (hsign :
      (∀ y ∈ s, (F ⟨a,y⟩).re ≤ 0) ∨ (∀ y ∈ s, 0 ≤ (F ⟨a,y⟩).re)) :
    MonotoneOn (member F a) s ∨ AntitoneOn (member F a) s := by
  rcases hsign with hneg | hpos
  · left
    intro c hc b hb hcb hmem
    exact h.up hs ha (hp hc) hcb (fun y hy => hneg y (hi.out hc hb hy)) hmem
  · right
    intro c hc b hb hcb hmem
    exact h.down_segment hs ha (hp hc) hcb (fun y hy => hpos y (hi.out hc hb hy)) hmem

end Data
end Plane.Ray
