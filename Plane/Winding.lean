import Mathlib

/-! # Vanishing winding and logarithms on a rectangle

A loop has zero winding if a continuous logarithm closes up. We need
only the dichotomy between zero and nonzero winding.
-/

noncomputable section
namespace Plane.Winding
open Set Complex

def Null (T : ℝ) (γ : ℝ → ℂ) : Prop :=
  ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 T) ∧ L 0 = L T ∧
    ∀ t ∈ Icc 0 T, exp (L t) = γ t

variable {T U : ℝ} {γ δ : ℝ → ℂ}

theorem log_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hs : Convex ℝ S) (hne : S.Nonempty) {g : E → ℂ}
    (hc : ContinuousOn g S) (hn : ∀ t ∈ S, g t ≠ 0) :
    ∃ L : E → ℂ, ContinuousOn L S ∧ ∀ t ∈ S, exp (L t) = g t := by
  classical
  let := hs.contractibleSpace hne
  let := hs.locallyPathConnectedSpace
  obtain ⟨s,h⟩ := hne
  let F : C(S,ℂ) := ⟨S.domRestrict g,continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨l,⟨_,he⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := ⟨s,h⟩) (exp_log (hn s h)) (fun x => hn _ x.property)
  let L (t : E) := if h : t ∈ S then l ⟨t,h⟩ else 0
  have hv (x : S) : L x.val = l x := by simp [L]
  exact ⟨L,continuousOn_iff_continuous_domRestrict.mpr
    (l.continuous.congr (fun q => (hv q).symm)),fun t ht => by
      rw [hv ⟨t,ht⟩]; exact congrFun he ⟨t,ht⟩⟩

theorem unique (ht : 0 ≤ T) (hc : ContinuousOn γ (Icc 0 T))
    (hd : ContinuousOn δ (Icc 0 T)) (h0 : γ 0 = δ 0)
    (he : ∀ t ∈ Icc 0 T, exp (γ t) = exp (δ t)) : γ T = δ T := by
  let S := Icc (0 : ℝ) T
  have hs : Convex ℝ S := convex_Icc _ _
  let := hs.contractibleSpace ⟨0,left_mem_Icc.mpr ht⟩
  let := hs.locallyPathConnectedSpace
  let G : C(S,ℂ) := ⟨S.domRestrict γ,continuousOn_iff_continuous_domRestrict.mp hc⟩
  let D : C(S,ℂ) := ⟨S.domRestrict δ,continuousOn_iff_continuous_domRestrict.mp hd⟩
  let F : C(S,ℂ) := ⟨exp ∘ γ ∘ Subtype.val,continuous_exp.comp G.continuous⟩
  have hu := isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := ⟨0,left_mem_Icc.mpr ht⟩) (e₀ := γ 0) rfl (fun _ => exp_ne_zero _)
  have h : G = D := hu.unique ⟨rfl,rfl⟩ ⟨h0.symm,funext fun t => (he _ t.property).symm⟩
  exact DFunLike.congr_fun h ⟨T,right_mem_Icc.mpr ht⟩

theorem transport (ht : 0 ≤ T) (hu : 0 ≤ U) {H : ℝ × ℝ → ℂ}
    (hc : ContinuousOn H (Icc 0 T ×ˢ Icc 0 U))
    (hn : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 U, H (t,u) ≠ 0)
    (hp : ∀ u ∈ Icc 0 U, H (0,u) = H (T,u))
    (hz : Null T (fun t => H (t,0))) : Null T (fun t => H (t,U)) := by
  have ht₀ := left_mem_Icc.mpr ht
  have ht₁ := right_mem_Icc.mpr ht
  have hu₀ := left_mem_Icc.mpr hu
  have hu₁ := right_mem_Icc.mpr hu
  obtain ⟨L,hL,hE⟩ := log_on ((convex_Icc (0:ℝ) T).prod (convex_Icc (0:ℝ) U))
    ⟨(0,0),ht₀,hu₀⟩ hc (fun _ h => hn _ h.1 _ h.2)
  have hv (u) (h : u ∈ Icc 0 U) : ContinuousOn (fun t => L (t,u)) (Icc 0 T) :=
    hL.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h' => ⟨h',h⟩)
  have hw (t) (h : t ∈ Icc 0 T) : ContinuousOn (fun u => L (t,u)) (Icc 0 U) :=
    hL.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h' => ⟨h,h'⟩)
  refine ⟨fun t => L (t,U),hv _ hu₁,?_,fun t h => hE _ ⟨h,hu₁⟩⟩
  refine unique hu (hw _ ht₀) (hw _ ht₁) ?_ (fun u h => by
    rw [hE _ ⟨ht₀,h⟩,hE _ ⟨ht₁,h⟩,hp _ h])
  obtain ⟨g,hg,hg',he⟩ := hz
  change ∀ t ∈ Icc 0 T, exp (g t) = H (t,0) at he
  have h := unique ht (hv _ hu₀)
    ((hg.sub (continuousOn_const (c := g 0))).add (continuousOn_const (c := L (0,0))))
    (by change _ = g 0 - g 0 + L (0,0); simp) (by
      intro t h
      change exp (L (t,0)) = exp (g t - g 0 + L (0,0))
      rw [hE _ ⟨h,hu₀⟩,exp_add,exp_sub,he t h,hE _ ⟨ht₀,hu₀⟩,
        ← he 0 ht₀, div_mul_cancel₀ _ (exp_ne_zero _)])
  change L (T,0) = g T - g 0 + L (0,0) at h
  rw [hg',sub_self,zero_add] at h
  exact h.symm

end Plane.Winding
