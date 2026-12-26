import Plane.CircuitEnds

/-! # Propagating comparisons back through a blow-up -/
noncomputable section
namespace Plane.Foliate.Circuit
open Filter Topology Set BlowupJet
variable {α : Type*} {C : Labels α} {L : ℂ → ℝ} {i j b : Bool} {k : α}

def Children (C : Labels α) (L : ℂ → ℝ) (b i j : Bool) :=
  ∀ (s : Bool) (c : ℝ), (s = true → c = 0) → ∀ u, compatible b i j s c u →
    Across C (pull L s c) (old b s c) u (retained i j s u)

private theorem same {b i j v : Bool}
    (h : Children C L b i j) (hv : b = true → v = j)
    (hk : Slab C (pull L false 0) b i (retained i j false i) k) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 < sign v*t → X C L i t = k := by
  obtain ⟨l,hl⟩ := h true 0 (fun _ => rfl) v (by
    simp only [compatible,ite_true]
    intro hb
    rw [hv hb]
    exact mul_self_pos.mpr (sign_ne _))
  have hl' : Slab C (pull L true 0) true v (retained i v true v) l := hl
  have hm : Slab C (pull L false 0) b i (retained i v false i) k := by
    cases b
    · simpa [Slab] using hk
    rw [hv rfl]
    exact hk
  have he : k = l := by
    refine glue ?_ (fan_left hm) (fan_right hl')
    intro t ht
    have hn : slope i v*t ≠ 0 := mul_ne_zero (slope_ne i v) ht.ne'
    have hp := h false (slope i v*t) (by simp) i (by
      refine ⟨mul_self_pos.mpr (sign_ne _),fun hb _ => ?_⟩
      rw [← hv hb,mul_comm (sign v) (sign i)]
      change 0 < slope i v*(slope i v*t)
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.mpr (slope_ne _ _)) ht)
    rw [show old b false (slope i v*t) = false by simp [old,hn]] at hp
    exact fan_of_free C L i v hp
  filter_upwards [hl'.2 rfl] with t ht hp
  rw [he,← vertical (j := v) hp]
  exact ht hp

theorem Children.across (h : Children C L b i j) : Across C L b i j := by
  have h₀ := h false 0 (by simp) i (by
    refine ⟨mul_self_pos.mpr (sign_ne _),?_⟩
    simp)
  rw [show old b false 0 = b by simp [old]] at h₀
  obtain ⟨k,hk⟩ := h₀
  refine ⟨k,?_,?_⟩
  · cases b
    · filter_upwards [self_mem_nhdsWithin,same (v := false) h (by simp) hk,
        same (v := true) h (by simp) hk] with t ht hp hn _
      rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h'|h'
      · exact hn (by simpa [sign])
      exact hp (by simpa [sign])
    exact (same (v := j) h (fun _ => rfl) hk).mono fun _ ht hp => ht (hp rfl)
  intro hb
  filter_upwards [hk.2 hb] with t ht hp
  rw [← horizontal (i := i) hp]
  exact ht hp

end Plane.Foliate.Circuit
