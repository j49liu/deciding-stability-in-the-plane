import Plane.CircuitCornerDefs

/-! # Changes of clock, coordinate signs, and axis order in a corner -/

noncomputable section
namespace Plane.Foliate.Circuit
open Filter Topology BlowupJet BlowupLift

variable {α : Type*} {C : Labels α} {L : ℂ → ℝ} {P : ℂ → Prop}
  {V W : ℂ → ℂ} {i j : Bool}

/-- Tangency allows a different speed, of either sign, at every point. -/
theorem Tracks.parallel (h : Tracks V P L)
    (he : ∀ᶠ w in 𝓝 (0:ℂ), ∃ r : ℝ, W w = r • V w) :
    Tracks W P L := by
  obtain ⟨U,hU,ht⟩ := h
  refine ⟨_,(eventually_mem_set.mpr hU).and he,fun z hz => ht z ?_⟩
  intro t hu
  obtain ⟨⟨hm,r,hr⟩,hp,s,hs⟩ := hz t hu
  refine ⟨hm,hp,s*r,?_⟩
  rwa [hr,smul_smul] at hs

theorem Tracks.interchange (h : Tracks V quadrant L) :
    Tracks (field true V) quadrant (L ∘ orient true) := by
  obtain ⟨U,hU,ht⟩ := h
  have ho : Tendsto (orient true) (𝓝 0) (𝓝 0) := by
    simpa only [orient_zero] using (analytic_orient true 0).continuousAt.tendsto
  refine ⟨_,ho hU,fun z hz => ht (orient true ∘ z) ?_⟩
  intro t hu
  obtain ⟨hm,⟨hp,hq⟩,r,hr⟩ := hz t hu
  refine ⟨hm,⟨hq,hp⟩,r,?_⟩
  have hd := deriv_orient true hr
  rw [orient_smul,field,orient_twice] at hd
  exact hd

theorem Across.interchange (h : Across C (L ∘ orient true) true false false) :
    Across C L true false false := by
  obtain ⟨k,hx,hy⟩ := h
  refine ⟨k,?_,fun _ => ?_⟩
  · filter_upwards [hy rfl] with x hx' hp using hx' (hp rfl)
  filter_upwards [hx] with x hx' hp using hx' (fun _ => hp)

theorem Tracks.reflect (h : Tracks V (region true i j) L) :
    Tracks (conjugate i j V) quadrant (L ∘ mirror i j) := by
  obtain ⟨U,hU,ht⟩ := h
  have ho : Tendsto (mirror i j) (𝓝 0) (𝓝 0) := by
    simpa only [mirror_zero] using (mirror_analytic i j 0).continuousAt.tendsto
  refine ⟨_,ho hU,fun z hz => ht (mirror i j ∘ z) ?_⟩
  intro t hu
  obtain ⟨hm,⟨hp,hq⟩,r,hr⟩ := hz t hu
  refine ⟨hm,⟨scale_pos i hp,fun _ => scale_pos j hq⟩,r,?_⟩
  have hd : HasDerivAt (mirror i j ∘ z) (mirror i j (r • conjugate i j V (z t))) t :=
    deriv_pair ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hr).const_mul (sign i))
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hr).const_mul (sign j))
  have he (w : ℂ) : mirror i j (r • w) = r • mirror i j w := by
    apply Complex.ext <;> simp [mirror,mul_left_comm]
  rw [he,conjugate,mirror_twice] at hd
  exact hd

theorem Across.reflect (h : Across C (L ∘ mirror i j) true false false) :
    Across C L true i j := by
  obtain ⟨k,hx,hy⟩ := h
  have hn (u : Bool) :
      Tendsto (fun t => sign u * t) (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := by
    simpa only [sub_zero] using pos_shift (sign_ne u) (c := 0)
  refine ⟨k,?_,fun _ => ?_⟩
  · filter_upwards [(hn j).eventually hx] with t ht hp
    have he := ht (fun _ => by simpa [sign] using hp rfl)
    simpa only [X,Function.comp_apply,mirror,show sign false = 1 from rfl,one_mul,sign_sq] using! he
  filter_upwards [(hn i).eventually (hy rfl)] with t ht hp
  have he := ht (by simpa [sign] using hp)
  simpa only [Y,Function.comp_apply,mirror,show sign false = 1 from rfl,one_mul,sign_sq] using! he

end Plane.Foliate.Circuit
