import Plane.ReturnCases

/-!
# Accumulating labelled circles

The label predicate can describe omitted indices or accepted indices.
Only the asymptotics of the corresponding radii enter the argument.
-/
namespace Plane.Return
open Filter Set Topology

variable {P : ℝ → ℝ} {a : ℝ} {R : ℕ → ℝ} {L : ℕ → Prop}

theorem labelled_accumulation (hp : ∀ n, 0 < R n) (ht : Tendsto R atTop (𝓝 0))
    (h : Near fun r => P r = r ↔ ∃ n, L n ∧ R n = r) :
    Often (fun r => P r = r) ↔ Set.Infinite {n | L n} := by
  rw [Often.congr h]
  constructor
  · intro ho hfin
    have h0 : (0 : ℝ) ∈ (R '' {n | L n})ᶜ := by
      rintro ⟨n,_,he⟩
      exact (hp n).ne' he
    have hn := (hfin.image R).isClosed.isOpen_compl.eventually_mem h0
    obtain ⟨δ,hd,hδ⟩ := near_iff.mpr (hn.filter_mono nhdsWithin_le_nhds)
    obtain ⟨x,hx,n,hl,hr⟩ := ho _ hd
    exact hδ x hx ⟨n,hl,hr⟩
  · intro hi ε he
    obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
    obtain ⟨m,hm,h⟩ := hi.exists_gt n
    exact ⟨R m,⟨hp _,hn m h.le⟩,m,hm,rfl⟩

theorem Germ.labelled_outward (g : Germ P a) (hp : ∀ n, 0 < R n)
    (ht : Tendsto R atTop (𝓝 0)) (h : Near fun r => P r = r ↔ ∃ n, L n ∧ R n = r)
    (hs : Near fun r => r ≤ P r) :
    (LS P ↔ Set.Infinite {n | L n}) ∧ ¬ LAS P := by
  have hn : ¬ LAS P := by
    rw [g.las_iff,not_near_iff]
    exact (hs.imp (fun _ hr => not_lt.mpr hr)).often
  rw [← labelled_accumulation hp ht h,← g.stable_not_attractive]
  exact ⟨⟨fun hl => ⟨hl,hn⟩,And.left⟩,hn⟩

theorem Germ.labelled_inward (g : Germ P a) (hp : ∀ n, 0 < R n)
    (ht : Tendsto R atTop (𝓝 0)) (h : Near fun r => P r = r ↔ ∃ n, L n ∧ R n = r)
    (hs : Near fun r => P r ≤ r) :
    LS P ∧ (LAS P ↔ Set.Finite {n | L n}) := by
  have hl := g.ls_iff.mpr hs.often
  have he := g.stable_not_attractive.trans (labelled_accumulation hp ht h)
  simpa [hl,not_infinite] using And.intro hl (not_congr he)

end Plane.Return
