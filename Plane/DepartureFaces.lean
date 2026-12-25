import Plane.Departure

/-!
# Local face conditions in planar coordinates

Only a germ of the velocity estimates is used. Compactness of the unit
portion of a barrier lets us shorten the strip to fit that germ.
-/

noncomputable section
namespace Plane.Departure
open Complex Set Metric Filter Topology

def Leaves (F : ℂ → ℂ) :=
  ∃ γ : ℝ → ℂ, Tendsto γ atBot (𝓝 0) ∧
    ∀ t, t ≤ 0 → HasDerivAt γ (F (γ t)) t ∧ 0 < (γ t).re

def portion (g : ℂ → ℝ) (d : ℝ) := {z | 0 ≤ z.re ∧ z.re ≤ d ∧ g z ≤ 0}

def Faces (F : ℂ → ℂ) (g : ℂ → ℝ) (β : ℝ) (z : ℂ) :=
  0 < z.re → g z ≤ 0 → 0 < (F z).re ∧
    (g z = 0 → ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt g L z ∧ 0 < β * L (F z))

variable {F : ℂ → ℂ} {g : ℂ → ℝ} {β : ℝ} {ψ : ℝ → ℝ}

theorem shorten (hK : IsCompact (portion g 1))
    (ht : ∀ z : ℂ, z.re = 0 → g z ≤ 0 → z = 0)
    {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (portion g δ) ∧ ∀ z ∈ portion g δ, P z := by
  obtain ⟨ε,hε,hu⟩ := Metric.eventually_nhds_iff.mp h
  have hh : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z ∈ portion g δ, ‖z‖ < ε := by
    let A := portion g 1 ∩ {z | ε ≤ ‖z‖}
    have hc : IsCompact A := hK.inter_right (isClosed_le continuous_const continuous_norm)
    by_cases hn : A.Nonempty
    · obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hn continuous_re.continuousOn
      have hp : 0 < z.re := hz.1.1.lt_of_ne (fun he => by
        have h0 := ht z he.symm hz.1.2.2
        exact hε.not_ge (by simpa [h0] using hz.2 : ε ≤ 0))
      refine ⟨z.re/2,half_pos hp,(half_lt_self hp).le.trans hz.1.2.1,fun w hw => ?_⟩
      by_contra! he
      have hw' : w ∈ A :=
        ⟨⟨hw.1,hw.2.1.trans ((half_lt_self hp).le.trans hz.1.2.1),hw.2.2⟩,he⟩
      exact (half_lt_self hp).not_ge ((hm hw').trans hw.2.1)
    exact ⟨1,one_pos,le_rfl,fun z hz => lt_of_not_ge (fun he => hn ⟨z,hz,he⟩)⟩
  obtain ⟨δ,hδ,hle,hsmall⟩ := hh
  have he : portion g δ = portion g 1 ∩ {z | z.re ≤ δ} := by
    exact Set.ext fun _ => ⟨fun h => ⟨⟨h.1,h.2.1.trans hle,h.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2⟩⟩
  refine ⟨δ,hδ,by rw [he]; exact hK.inter_right (isClosed_le continuous_re continuous_const),
    fun z hz => hu (by rw [dist_zero_right]; exact hsmall _ hz)⟩

theorem of_faces (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hg : Continuous g) (hK : IsCompact (portion g 1))
    (ht : ∀ z : ℂ, z.re = 0 → g z ≤ 0 → z = 0)
    (hc : Continuous ψ) (hψ : ψ 0 = 0) (hin : ∀ x, 0 < x → g ⟨x,ψ x⟩ < 0)
    (hβ : β ≠ 0) (h : ∀ᶠ z in 𝓝 0, Faces F g β z) : Leaves F := by
  obtain ⟨δ,hδ,hcompact,h'⟩ := shorten hK ht h
  have hs (ε : ℝ) (hε : 0 < ε) :
      ∃ z : ℂ, ‖z‖ < ε ∧ 0 < z.re ∧ z.re < δ ∧ g z < 0 := by
    obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) (ε/2)
      (half_pos hε)
    obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hδ (lt_min hr (half_pos hε)))
    obtain ⟨hd,ha,hb⟩ := and_congr_right' lt_min_iff |>.mp (lt_min_iff.mp hx')
    have hψx : |ψ x| < ε/2 := by
      simpa only [Real.dist_eq,hψ,sub_zero] using
        hr' (show dist x 0 < r by rwa [Real.dist_eq,sub_zero,abs_of_pos hx])
    refine ⟨⟨x,ψ x⟩,(norm_le_abs_re_add_abs_im _).trans_lt ?_,hx,hd,hin x hx⟩
    change |x| + |ψ x| < ε
    rw [abs_of_pos hx]
    linarith
  let S : Strip ℂ := ⟨reCLM,g,δ,hδ,hg,hcompact,ht,hs⟩
  obtain ⟨γ,hγ,hd⟩ := S.departure hf hz
    (fun z hK' hx => (h' z hK' hx hK'.2.2).1) hβ
    (fun z hK' hx => (h' z hK' hx hK'.2.2).2)
  exact ⟨γ,hγ,fun t ht' => ⟨(hd t ht').1,(hd t ht').2.2⟩⟩

theorem compact_of_bound (hg : Continuous g) {M : ℝ}
    (h : ∀ z : ℂ, z ∈ portion g 1 → |z.im| ≤ M) : IsCompact (portion g 1) := by
  apply (isCompact_closedBall (0 : ℂ) (1+M)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_re continuous_const).inter (isClosed_le hg continuous_const))
  intro z hz
  rw [mem_closedBall_zero_iff]
  exact (norm_le_abs_re_add_abs_im z).trans
    (add_le_add (by rw [abs_of_nonneg hz.1]; exact hz.2.1) (h z hz))

end Plane.Departure
