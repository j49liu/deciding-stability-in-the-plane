import Plane.ScoreStrip
import Plane.Orbit

/-! # Forward invariance under the actual planar ODE -/
noncomputable section
namespace Plane.Escape
open Real Filter Set Topology

private theorem right_face {f : ℝ → ℝ} {f' t a : ℝ}
    (hd : HasDerivWithinAt f f' (Ici t) t) (ha : a ≤ f t)
    (h : f t = a → 0 < f') : ∀ᶠ s in 𝓝[>] t, a ≤ f s := by
  rcases ha.lt_or_eq with ha|ha
  · exact (hd.Ioi_of_Ici.continuousWithinAt.eventually (Ioi_mem_nhds ha)).mono
      (fun _ h => le_of_lt h)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd.Ioi_of_Ici
  filter_upwards [ht.eventually (Ioi_mem_nhds (h ha.symm)),self_mem_nhdsWithin] with s hs hst
  change 0 < slope f t s at hs
  rw [slope_def_field] at hs
  exact ha.le.trans (sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hst)).mp hs)).le

def Path (M : ℕ) (H : Formula) (e : ℕ) (x y : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt x (field M H e ![x t,y t] 0) (Ici 0) t ∧
    HasDerivWithinAt y (field M H e ![x t,y t] 1) (Ici 0) t

variable {H : Formula} {U : ℕ → ℕ → Prop} {e n M : ℕ} {x y : ℝ → ℝ}

theorem path_of_solves {z : Pt} {γ : ℝ → Pt} (h : ODE.Solves (field M H e) z γ) :
    Path M H e (fun t => γ t 0) (fun t => γ t 1) := by
  intro t ht
  have hd := hasDerivWithinAt_pi.mp (h.2 t ht)
  exact ⟨hd 0,hd 1⟩

namespace Path
variable (p : Path M H e x y)

include p

theorem cx : ContinuousOn x (Ici 0) := fun t ht => (p t ht).1.continuousWithinAt
theorem cy : ContinuousOn y (Ici 0) := fun t ht => (p t ht).2.continuousWithinAt

theorem strip_invariant (hH : BandScore U H) (hn : 1 ≤ n) (hu : ¬ U e n)
    (hs : Strip n (x 0) (y 0)) (T : ℝ) (hT : 0 ≤ T) : Strip n (x T) (y T) := by
  let S := {t | Strip n (x t) (y t)}
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    have hp : IsClosed {p : ℝ × ℝ | Strip n p.1 p.2} := by
      unfold Strip
      have hd : Continuous (fun p : ℝ × ℝ => p.2 - π*n) := by fun_prop
      have hx : Continuous (fun p : ℝ × ℝ => 8*p.1*(p.2-π*n)) := by fun_prop
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const hx).inter (isClosed_le hd continuous_const))
    rw [inter_comm]
    exact ((p.cx.prodMk p.cy).mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc hp
  refine hclosed.Icc_subset_of_forall_mem_nhdsWithin hs ?_ (right_mem_Icc.mpr hT)
  rintro t ⟨ht,hc'⟩
  have hst : Strip n (x t) (y t) := ht
  obtain ⟨h₁,h₂,h₃⟩ := strip_signs hH M hn hu hst
  have hx' := (p t hc'.1).1.mono (Ici_subset_Ici.mpr hc'.1)
  have hy' := (p t hc'.1).2.mono (Ici_subset_Ici.mpr hc'.1)
  have hp := right_face hx' hst.1 h₁
  have hq := right_face ((hx'.const_mul 8).mul (hy'.sub_const (π*n))) hst.2.1
    (fun hb => by linarith [h₃ hb])
  have hr := right_face (hy'.sub_const (π*n)).neg (neg_le_neg hst.2.2)
    (fun _ => neg_pos.mpr h₂)
  exact (hp.and (hq.and hr)).mono (fun _ h => ⟨h.1,h.2.1,neg_le_neg_iff.mp h.2.2⟩)

end Path
end Plane.Escape
