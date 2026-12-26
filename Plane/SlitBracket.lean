import Plane.Slit

/-! # Every transverse first hit has a rational certificate -/
noncomputable section
namespace Plane.Slit
open Filter Set Topology Evolution Return
open scoped ComplexConjugate

variable {f : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {T r y : ℝ} {G : ℝ → Prop}

theorem arrival_in (D : Data f F v r T y) (hd : f.Solves F) (hg : ∀ᶠ s in 𝓝 y, G s)
    {B : ℝ → Prop} (hB : ∀ᶠ t in 𝓝 T, B t) :
    ∃ m u : ℚ, (m:ℝ) < T ∧ T < (u:ℝ) ∧ B u ∧
      ∀ᶠ x in 𝓝 (pt v r), Bracket f v x G m u := by
  let z := pt v r
  let A := fun p : ℂ × ℝ => f.run p.1 p.2
  have hA : ContinuousAt A (z,T) := f.continuous.continuousAt (f.domain.mem_nhds D.live)
  have hp : ContinuousAt (fun p => proj v (A p)) (z,T) :=
    Complex.continuous_re.continuousAt.comp (hA.mul continuousAt_const)
  have hp' : proj v (A (z,T)) = y := by unfold A z; rw [D.hit,(coordinates D.unit y).1]
  have ha : ∀ᶠ p : ℂ × ℝ in 𝓝 (z,T), f.live p.1 p.2 ∧
      0 < proj v (A p) ∧ G (proj v (A p)) := by
    have hh : ∀ᶠ s in 𝓝 (proj v (A (z,T))), 0 < s ∧ G s := by
      rw [hp']
      exact (lt_mem_nhds D.target).and hg
    exact (eventually_mem_set.mpr (f.domain.mem_nhds D.live)).and (hp.tendsto.eventually hh)
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp ha
  have hs := side_change (v := v) hd D.pos.le D.live
    (by rw [D.hit,(coordinates D.unit y).2]) (by rw [D.hit]; exact D.arrive)
  obtain ⟨a,b,ht,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hs.and ((eventually_mem_set.mpr hV).and (lt_mem_nhds D.pos))).and hB)
  obtain ⟨m,hm,hm'⟩ := exists_rat_btwn ht.1
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn ht.2
  have hm₁ := (hh (show (m:ℝ) ∈ Ioo a b from ⟨hm,hm'.trans ht.2⟩)).1
  obtain ⟨hu₁,hbu⟩ := hh (show (u:ℝ) ∈ Ioo a b from ⟨ht.1.trans hu,hu'⟩)
  have hc (t : ℝ) (h : t ∈ V) : ContinuousAt (fun x => side v (f.run x t)) z := by
    have hl := (hsub (show (z,t) ∈ U ×ˢ V from ⟨mem_of_mem_nhds hU,h⟩)).1
    exact Complex.continuous_im.continuousAt.comp
      (((f.continuous.continuousAt (f.domain.mem_nhds hl)).comp (f := fun x => (x,t))
        (continuousAt_id.prodMk continuousAt_const)).mul continuousAt_const)
  refine ⟨m,u,hm',hu,hbu,?_⟩
  filter_upwards [hU,(hc m hm₁.2.1).tendsto.eventually (gt_mem_nhds (hm₁.1.1 hm')),
    (hc u hu₁.2.1).tendsto.eventually (lt_mem_nhds (hu₁.1.2 hu))] with x hx hxm hxu
  refine ⟨hm'.trans hu,hm₁.2.2,hxm,hxu,fun t h => ?_⟩
  exact hsub (show (x,t) ∈ U ×ˢ V from ⟨hx,
    (hh (show t ∈ Ioo a b from ⟨hm.trans_le h.1,h.2.trans_lt hu'⟩)).1.2.1⟩)

theorem arrival (D : Data f F v r T y) (hd : f.Solves F) (hg : ∀ᶠ s in 𝓝 y, G s) :
    ∃ m u : ℚ, (m:ℝ) < T ∧ T < (u:ℝ) ∧
      ∀ᶠ x in 𝓝 (pt v r), Bracket f v x G m u := by
  obtain ⟨m,u,hm,hu,_,h⟩ := arrival_in D hd hg (B := fun _ => True)
    (Eventually.of_forall fun _ => trivial)
  exact ⟨m,u,hm,hu,h⟩

end Plane.Slit
