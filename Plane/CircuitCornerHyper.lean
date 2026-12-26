import Plane.CircuitCornerDefs

/-! # Comparison of section labels across a hyperbolic corner -/

noncomputable section
namespace Plane.Foliate.Circuit
open Filter Topology Set

variable {α : Type*} {C : Labels α}

theorem DampedLaw.hyper (hD : DampedLaw C) (hC : Admissible C) : HyperLaw C := by
  intro a L ha hp ht
  obtain ⟨h,k,he⟩ := Hyper.normalize ha hp
  obtain ⟨U,hU,ht⟩ := ht
  obtain ⟨δ,hδ,ht'⟩ := he.transition hU
  obtain ⟨ε,hε,hE⟩ := hD he.kernel_analytic
  have hh : Tendsto h (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [he.zero] using
        he.analytic.continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with y hy using (he.positive _).mpr hy
  apply across_of_comparison
  filter_upwards [hh (Ioo_mem_nhdsGT hδ),hh (Ioo_mem_nhdsGT hε),
    he.left.filter_mono nhdsWithin_le_nhds] with y hy hy' hk
  filter_upwards [Ioo_mem_nhdsGT hδ,Ioo_mem_nhdsGT hε] with c hc hc'
  obtain ⟨E,hz,htag⟩ := hE (h y) c (a 0) hy' hc' hp
  obtain ⟨hm,hl,hp'⟩ := ht' (h y) c hy hc E hz
  let p := fun x => E (Real.log (c/x))
  let g := fun z : ℝ => L ⟨c,z⟩
  have hub : (fun x : ℝ => L ⟨x,y⟩) =ᶠ[𝓝[>] 0] ((g ∘ k) ∘ p) := by
    filter_upwards [Ioo_mem_nhdsGT hc.1] with x hx
    obtain ⟨w,h₀,h₁,hw⟩ := hp' x hx
    have hend := ht w (fun t hu =>
      ⟨(hw t hu).1,⟨(hw t hu).2.1,(hw t hu).2.2.1⟩,_,(hw t hu).2.2.2⟩)
    rw [h₀,h₁] at hend
    simpa only [Hyper.inverse,hk] using! hend
  have heq := (hC.congr hub).trans ((htag hm hl (g ∘ k)).trans
    (hC.analytic g he.inverse he.origin (by rw [he.inverse_tangent]; exact one_pos)))
  simpa only [X,Y,BlowupJet.sign,Bool.false_eq_true,ite_false,one_mul] using! heq

end Plane.Foliate.Circuit
