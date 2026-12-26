import Plane.SectorFanStrip

/-! # The finite family of complementary sectors -/
noncomputable section
namespace Plane.Sector.Fan
open Slit Monodromy Filter Set Topology Real
open scoped Classical

variable {ι : Type} {R : ℝ} (P : Fan ι R)

/-- The arms below a direction in the chart based at the distinguished arm. -/
def Cut := {A : Set ι // ∀ i ∈ A, ∀ j ∉ A, ∀ r ∈ Ioo 0 R, P.angle i r < P.angle j r}

instance [Finite ι] : Finite P.Cut := by unfold Cut; infer_instance

variable [Fintype ι] [Nonempty ι]

def low (A : P.Cut) (r : ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => if i ∈ A.val then P.angle i r else -π)
def high (A : P.Cut) (r : ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => if i ∈ A.val then π else P.angle i r)

theorem low_cont (A : P.Cut) : ContinuousOn (P.low A) (Ioo 0 R) := by
  apply ContinuousOn.finset_sup'_apply (f := fun i r => if i ∈ A.val then P.angle i r else -π)
  intro i _
  by_cases hi : i ∈ A.val
  · simpa [hi] using P.angle_cont i
  · simp only [ite_eq_right hi]
    exact continuousOn_const

theorem high_cont (A : P.Cut) : ContinuousOn (P.high A) (Ioo 0 R) := by
  apply ContinuousOn.finset_inf'_apply (f := fun i r => if i ∈ A.val then π else P.angle i r)
  intro i _
  by_cases hi : i ∈ A.val
  · simp only [ite_eq_left hi]
    exact continuousOn_const
  · simpa [hi] using P.angle_cont i

theorem bounds (A : P.Cut) (r : ℝ) (hr : r ∈ Ioo 0 R) :
    -π ≤ P.low A r ∧ P.low A r < P.high A r ∧ P.high A r ≤ π := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  unfold low high
  refine ⟨le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i)), ?_,
    (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_⟩
  · split
    · exact (P.angle_mem i hr).1.le
    · exact le_rfl
  · rw [Finset.sup'_lt_iff]
    intro j _
    rw [Finset.lt_inf'_iff]
    intro k _
    split
    · rename_i hj
      split
      · exact (P.angle_mem j hr).2
      · exact A.property j hj k ‹_› r hr
    · split
      · exact neg_lt_self pi_pos
      · exact (P.angle_mem k hr).1
  · split
    · exact le_rfl
    · exact (P.angle_mem i hr).2.le

def region (A : P.Cut) := P.strip (P.low A) (P.high A)

theorem region_open (A : P.Cut) : IsOpen (P.region A) :=
  P.strip_open (P.low_cont A) (P.high_cont A) (fun r hr => (P.bounds A r hr).2.2)

theorem region_connected (hR : 0 < R) (A : P.Cut) : IsConnected (P.region A) :=
  P.strip_connected hR (P.low_cont A) (P.high_cont A) (P.bounds A)

theorem mem_region (A : P.Cut) (z : ℂ) :
    z ∈ P.region A ↔ ‖z‖ ∈ Ioo 0 R ∧ P.arg z ∈ Ioo (-π) π ∧
      ∀ i, (i ∈ A.val → P.angle i ‖z‖ < P.arg z) ∧ (i ∉ A.val → P.arg z < P.angle i ‖z‖) := by
  constructor
  · rintro ⟨hr,hl,hu⟩
    obtain ⟨ha, _, hb⟩ := P.bounds A _ hr
    refine ⟨hr, ⟨ha.trans_lt hl, hu.trans_le hb⟩, fun i => ?_⟩
    rw [low, Finset.sup'_lt_iff] at hl
    rw [high, Finset.lt_inf'_iff] at hu
    exact ⟨fun hi => by simpa [hi] using hl i (Finset.mem_univ i),
      fun hi => by simpa [hi] using hu i (Finset.mem_univ i)⟩
  · rintro ⟨hr,ha,hh⟩
    refine ⟨hr, ?_, ?_⟩
    · rw [low, Finset.sup'_lt_iff]
      intro i _
      split
      · exact (hh i).1 ‹_›
      · exact ha.1
    · rw [high, Finset.lt_inf'_iff]
      intro i _
      split
      · exact ha.2
      · exact (hh i).2 ‹_›

theorem disjoint : Pairwise (fun i j => Disjoint (P.region i) (P.region j)) := by
  intro A B h
  apply Set.disjoint_left.mpr
  intro z ha hb
  have h₁ := ((P.mem_region A z).mp ha).2.2
  have h₂ := ((P.mem_region B z).mp hb).2.2
  apply h
  apply Subtype.ext
  ext i
  exact ⟨fun hi => by_contra fun hn => not_lt_of_ge ((h₁ i).1 hi).le ((h₂ i).2 hn),
    fun hi => by_contra fun hn => not_lt_of_ge ((h₂ i).1 hi).le ((h₁ i).2 hn)⟩

theorem covered (z : ℂ) :
    (∃ A, z ∈ P.region A) ↔ ‖z‖ ∈ Ioo 0 R ∧ ¬ On (P.base ‖z‖) z ∧
      ∀ i, ¬ On (P.arm i ‖z‖) z := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨hr,ha,hh⟩ := (P.mem_region A z).mp hA
    have hu := P.unit _ hr.1.le
    refine ⟨hr, fun h => ha.2.ne (phase_on hu h), fun i hn => ?_⟩
    have he : P.arg z = P.angle i ‖z‖ :=
      (phase_eq_on hu (P.units i _ hr) (norm_pos_iff.mp hr.1)).mpr hn
    by_cases hi : i ∈ A.val
    · exact ((hh i).1 hi).ne he.symm
    · exact ((hh i).2 hi).ne he
  · rintro ⟨hr,hn,hw⟩
    have hu := P.unit _ hr.1.le
    have hz := norm_pos_iff.mp hr.1
    let A := {i | P.angle i ‖z‖ < P.arg z}
    have hh (i : ι) (hi : i ∉ A) : P.arg z < P.angle i ‖z‖ :=
      lt_of_le_of_ne (not_lt.mp hi)
        (fun h => hw i ((phase_eq_on hu (P.units i _ hr) hz).mp h))
    let B : P.Cut := ⟨A, fun _ hi j hj _ hr' =>
      P.ordered hr (lt_trans (show _ < P.arg z from hi) (hh j hj)) hr'⟩
    exact ⟨B, (P.mem_region _ _).mpr ⟨hr,phase_mem hu hz hn,fun i => ⟨id,hh i⟩⟩⟩

end Plane.Sector.Fan
