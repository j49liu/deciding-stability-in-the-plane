import Plane.SectorFanAngle

/-! # The region between two continuous angular graphs -/
noncomputable section
namespace Plane.Sector.Fan
open Slit Monodromy Filter Set Topology Real

variable {ι : Type} {R : ℝ} (P : Fan ι R) {a b : ℝ → ℝ}

def strip (a b : ℝ → ℝ) : Set ℂ :=
  {z | ‖z‖ ∈ Ioo 0 R ∧ P.arg z ∈ Ioo (a ‖z‖) (b ‖z‖)}

theorem strip_open (ha : ContinuousOn a (Ioo 0 R)) (hb : ContinuousOn b (Ioo 0 R))
    (hb' : ∀ r ∈ Ioo 0 R, b r ≤ π) : IsOpen (P.strip a b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hr, hlo, hhi⟩
  have hn : ¬ On (P.base ‖z‖) z :=
    fun h => (hhi.trans_le (hb' _ hr)).ne (phase_on (P.unit _ hr.1.le) h)
  have hc := (P.arg_cont hr.1 hn).tendsto
  have ht := continuous_norm.tendsto z
  have hu := isOpen_Ioo.mem_nhds hr
  exact (ht.eventually_mem hu).and
    ((((ha.continuousAt hu).tendsto.comp ht).eventually_lt hc hlo).and
      (hc.eventually_lt ((hb.continuousAt hu).tendsto.comp ht) hhi))

def param (a b : ℝ → ℝ) (p : ℝ × ℝ) :=
  pt (turn (P.base p.1) (a p.1 + p.2 * (b p.1 - a p.1))) p.1

private theorem param_cont (ha : ContinuousOn a (Ioo 0 R)) (hb : ContinuousOn b (Ioo 0 R)) :
    ContinuousOn (P.param a b) (Ioo 0 R ×ˢ Ioo 0 1) := by
  let W := Ioo 0 R ×ˢ Ioo (0:ℝ) 1
  have h₁ : MapsTo Prod.fst W (Ioo 0 R) := fun _ h => h.1
  have hbase := P.curve.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst W (Ici (0:ℝ)) from fun _ h => h.1.1.le)
  have hl := ha.comp continuous_fst.continuousOn h₁
  have hr := hb.comp continuous_fst.continuousOn h₁
  have hd := hl.add (continuous_snd.continuousOn.mul (hr.sub hl))
  exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
    (((Complex.continuous_ofReal.comp_continuousOn hd).mul continuousOn_const).cexp.mul hbase.neg)

theorem strip_connected (hR : 0 < R) (ha : ContinuousOn a (Ioo 0 R))
    (hb : ContinuousOn b (Ioo 0 R))
    (hgap : ∀ r ∈ Ioo 0 R, -π ≤ a r ∧ a r < b r ∧ b r ≤ π) :
    IsConnected (P.strip a b) := by
  have he : P.param a b '' (Ioo 0 R ×ˢ Ioo 0 1) = P.strip a b := by
    ext z
    constructor
    · rintro ⟨⟨r,s⟩,⟨hr,hs⟩,rfl⟩
      change r ∈ Ioo 0 R at hr
      change s ∈ Ioo (0:ℝ) 1 at hs
      obtain ⟨h₁,h₂,h₃⟩ := hgap _ hr
      let u := a r + s * (b r - a r)
      have hu : u ∈ Ioo (a r) (b r) := by
        have hh := sub_pos.mpr h₂
        exact ⟨lt_add_of_pos_right _ (mul_pos hs.1 hh),
          by unfold u; nlinarith [mul_lt_mul_of_pos_right hs.2 hh]⟩
      have ht : u ∈ Ioo (-π) π := ⟨h₁.trans_lt hu.1,hu.2.trans_le h₃⟩
      have hv := P.unit r hr.1.le
      change ‖pt (turn (P.base r) u) r‖ ∈ Ioo 0 R ∧
        P.arg (pt (turn (P.base r) u) r) ∈ Ioo (a ‖pt (turn (P.base r) u) r‖)
          (b ‖pt (turn (P.base r) u) r‖)
      rw [arg, norm_pt (norm_turn hv u) hr.1.le, phase_pt _ _ hr.1, phase_turn hv ht]
      exact ⟨hr,hu⟩
    · rintro ⟨hr, hu⟩
      have hp := sub_pos.mpr (hgap _ hr).2.1
      let s := (P.arg z - a ‖z‖) / (b ‖z‖ - a ‖z‖)
      have hs : s ∈ Ioo (0:ℝ) 1 :=
        ⟨div_pos (sub_pos.mpr hu.1) hp, (div_lt_one hp).mpr (sub_lt_sub_right hu.2 _)⟩
      refine ⟨(‖z‖, s), ⟨hr,hs⟩, ?_⟩
      have ht : a ‖z‖ + s * (b ‖z‖ - a ‖z‖) = P.arg z := by
        unfold s
        rw [div_mul_cancel₀ _ hp.ne', add_sub_cancel]
      unfold param
      dsimp only
      rw [ht]
      exact recover_turn (P.unit _ hr.1.le) z
  rw [← he]
  exact ((isConnected_Ioo hR).prod (isConnected_Ioo zero_lt_one)).image _ (P.param_cont ha hb)

end Plane.Sector.Fan
