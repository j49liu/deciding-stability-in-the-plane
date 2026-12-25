import Plane.TransverseProjection

/-! # From the crossing order law to ordered sections -/

noncomputable section
namespace Plane.Transverse
open Set Filter Metric Topology Evolution

variable {F : ℂ → ℂ} {z : ℂ} {f b : Evolution ℂ}

def Chart.sectionData (C : Chart F z)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hr : f.Reverses b) (hd : f.Solves F) : Evolution.Section f b z where
  carrier := C.carrier
  tube := C.tube f b
  coord := C.X ∘ C.projection f b
  bound := 1
  center := C.center
  neighborhood := fun _ => C.neighborhood hf hb hr hd
  continuous := fun _ hx => C.contX.continuousAt.comp (C.proj_cont hf hb hr hd hx)
  injective := by
    intro x hx y hy he
    rw [Function.comp_apply,Function.comp_apply,C.fixed f b hx,C.fixed f b hy] at he
    exact C.inj (Complex.ext he (hx.1.trans hy.1.symm))
  project := by
    intro y hy
    obtain ⟨hh,t,ht,ht',he⟩ := C.projects hy
    refine ⟨t,⟨ht.1,ht'⟩,?_⟩
    rcases he with he | he
    · exact .inl (by rw [he]; exact ⟨hh,by simp [C.fixed f b hh]⟩)
    · exact .inr (by rw [he]; exact ⟨hh,by simp [C.fixed f b hh]⟩)

/-- Only the joint continuity of the evolution and the forward
differential equation are needed in addition to reversibility. -/
theorem ordered (ho : OrderLaw) (hc : Continuous F) (hz : ∀ z, z ≠ 0 → F z ≠ 0)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hr : f.Reverses b) (hd : f.Solves F) :
    f.OrderedSections b := by
  intro z hz'
  obtain ⟨C⟩ := chart_exists hc (hz z hz')
  let S := C.sectionData hf hb hr hd
  refine ⟨S,fun x hx => ?_⟩
  let γ := C.φ ∘ f.run x
  have hγ : ContinuousOn γ (Ici 0) := C.cont.comp_continuousOn
    (f.continuous.comp (f := fun t => (x,t))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => hf _ _ ht))
  have hi : InjOn γ (Ici 0) := by
    intro u hu v hv he
    have he' : f.run x u = f.run x v := C.inj he
    rcases lt_trichotomy u v with hlt|h|hgt
    · exact (hx (hr.returns_of_twice hu hlt (hf _ _ hv) he')).elim
    · exact h
    · exact (hx (hr.returns_of_twice hv hgt (hf _ _ hu) he'.symm)).elim
  have horder := ho γ C.a C.b C.span hγ hi (fun t ht => C.transverse hd hf x t ht.1 ht.2)
  have he : EqOn (fun t => (γ t).re) (S.coord ∘ f.run x) (crossings γ C.a C.b) := by
    intro t ht
    change C.X (f.run x t) = C.X (C.projection f b (f.run x t))
    rw [C.fixed f b ht.2]
  exact horder.imp (fun hm => hm.congr he) (fun hm => hm.congr he)

end Plane.Transverse
