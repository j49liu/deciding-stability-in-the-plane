import Plane.WeakTags

/-! # Comparison of section labels across a weak corner -/

noncomputable section
namespace Plane.Foliate.Circuit
open Set Filter Topology
open Weak (P Constant additive pole root root_pole endCoord length)
variable {α : Type*} {C : Labels α}

private def plane : P →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap

private theorem constant_of_tracks {f : P → ℝ} {L : ℂ → ℝ}
    (ht : Tracks (weakField f) quadrant L) :
    ∃ U ∈ 𝓝 (0:P), Constant f (L ∘ plane) U := by
  obtain ⟨U,hU,h⟩ := ht
  have hp : Tendsto plane (𝓝 0) (𝓝 0) := by simpa using (plane.continuous.tendsto (0:P))
  refine ⟨plane ⁻¹' U,hp hU,?_⟩
  intro w hw
  apply h (plane ∘ w)
  intro t he
  obtain ⟨hm,hx,hy,r,hr⟩ := hw t he
  refine ⟨hm,⟨hx,hy⟩,r,?_⟩
  have hd := plane.hasFDerivAt.comp_hasDerivAt t hr
  rw [map_smul] at hd
  exact hd

theorem AdditiveLaw.weak (hD : AdditiveLaw C) (hC : Admissible C) : WeakLaw C := by
  intro f L hf hz hp ht
  obtain ⟨U,hU,hL⟩ := constant_of_tracks ht
  let l := L ∘ plane
  obtain ⟨k,γ,M,e,he⟩ := additive hf hz hp
  obtain ⟨δ,hδ,ht'⟩ := he.transition hU
  obtain ⟨ε,hε,hd⟩ := hD he.remainder k he.order γ
  apply across_of_comparison
  filter_upwards [Ioo_mem_nhdsGT hδ,Ioo_mem_nhdsGT hε,
    (he.entrance hC l).filter_mono nhdsWithin_le_nhds] with b hb hb' hen
  filter_upwards [self_mem_nhdsWithin,he.exit hC hf hp hU hL,he.end_tends.eventually ht',
    he.end_tends.eventually hd] with s hs hEx hv htag
  let q := pole k (endCoord e s)
  have hq : 0 < q := htag.1
  have hxs : 0 < endCoord e s := (he.positive (s,0)).mpr hs
  have hroot : root k q = endCoord e s := root_pole he.order hxs
  obtain ⟨E,hz',hcode⟩ := htag.2 b hb'
  obtain ⟨hm,hl,hpath⟩ := hv.2 b hb E hz'
  let g := fun y => l (e.symm (endCoord e s,y))
  have heq : (fun x => l (e.symm (x,b))) =ᶠ[𝓝[>] 0] g ∘ (E ∘ length k q) := by
    filter_upwards [Ioo_mem_nhdsGT (Weak.root_pos k hq)] with x hx
    obtain ⟨w,h₀,h₁,hw⟩ := hpath x hx
    have he' := hL w (by
      intro t ht''
      obtain ⟨hu,hx,hy,r,_,hr⟩ := hw t ht''
      exact ⟨hu,hx,hy,r,hr⟩)
    change w 1 = e.symm (root k q,E (length k q x)) at h₁
    rw [h₀,h₁,hroot] at he'
    exact he'
  have hcompare := hen.trans ((hC.congr heq).trans ((hcode hm hl g).trans hEx))
  simpa only [X,Y,BlowupJet.sign,Bool.false_eq_true,ite_false,one_mul] using! hcompare

end Plane.Foliate.Circuit
