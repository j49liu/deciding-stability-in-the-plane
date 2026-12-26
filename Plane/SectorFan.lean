import Plane.SectorFanSlit

/-!
# Complementary sectors of a radial family of equilibrium branches

The finite type of cuts indexes a partition of the moving points.
The excluded directions extend continuously to zero, including
when several of the equilibrium branches are tangent.
-/
noncomputable section
namespace Plane.Sector
open Monodromy Set

variable {ι : Type} {R : ℝ} {F : ℂ → ℂ}

namespace Fan

/-- For data on a half-open disk, freeze the base at a smaller radius. -/
def truncate {ρ : ℝ} (hρ : 0 < ρ) (hR : ρ < R) (v : ℝ → ℂ) (w : ι → ℝ → ℂ)
    (hc : ContinuousOn v (Ico 0 R)) (hu : ∀ r ∈ Ico 0 R, ‖v r‖ = 1)
    (hw : ∀ i, ContinuousOn (w i) (Ioo 0 R))
    (hu' : ∀ i r, r ∈ Ioo 0 R → ‖w i r‖ = 1)
    (hd : ∀ i r, r ∈ Ioo 0 R → w i r ≠ v r)
    (hi : ∀ r ∈ Ioo 0 R, Function.Injective (fun i => w i r)) : Fan ι ρ where
  base r := v (min r ρ)
  arm := w
  curve := hc.comp ((continuous_id.min continuous_const).continuousOn)
    (fun _ h => ⟨le_min h hρ.le, (min_le_right _ _).trans_lt hR⟩)
  unit r hr := hu _ ⟨le_min hr hρ.le,(min_le_right _ _).trans_lt hR⟩
  curves i := (hw i).mono (Ioo_subset_Ioo le_rfl hR.le)
  units i r hr := hu' i r ⟨hr.1,hr.2.trans hR⟩
  different i r hr := by rw [min_eq_left hr.2.le]; exact hd i r ⟨hr.1,hr.2.trans hR⟩
  distinct r hr := hi r ⟨hr.1,hr.2.trans hR⟩

variable (P : Fan ι R)

def Equilibria (F : ℂ → ℂ) :=
  ∀ z : ℂ, ‖z‖ ∈ Ioo 0 R →
    (F z = 0 ↔ On (P.base ‖z‖) z ∨ ∃ i, On (P.arm i ‖z‖) z)

/-- Restrict the fan when a second local argument requires a smaller disk. -/
def shrink {ρ : ℝ} (h : ρ ≤ R) : Fan ι ρ where
  base := P.base
  arm := P.arm
  curve := P.curve
  unit := P.unit
  curves i := (P.curves i).mono (Ioo_subset_Ioo le_rfl h)
  units i r hr := P.units i r ⟨hr.1,hr.2.trans_le h⟩
  different i r hr := P.different i r ⟨hr.1,hr.2.trans_le h⟩
  distinct r hr := P.distinct r ⟨hr.1,hr.2.trans_le h⟩

theorem equilibria_of_list {L : List (ℝ → ℂ)}
    (he : ∀ r ∈ Ioo 0 R, ∀ z, (∃ v ∈ L, z = v r) ↔ z = P.base r ∨ ∃ i, z = P.arm i r)
    (hf : ∀ z : ℂ, ‖z‖ ∈ Ioo 0 R → (F z = 0 ↔ ∃ v ∈ L, On (v ‖z‖) z)) :
    P.Equilibria F := by
  intro z hz
  rw [hf z hz]
  constructor
  · rintro ⟨v,hv,h⟩
    rcases (he _ hz (v ‖z‖)).mp ⟨v,hv,rfl⟩ with h'|⟨i,h'⟩
    · exact .inl (h' ▸ h)
    · exact .inr ⟨i,h' ▸ h⟩
  rintro (h|⟨i,h⟩)
  · obtain ⟨v,hv,hw⟩ := (he _ hz _).mpr (.inl rfl)
    exact ⟨v,hv,hw ▸ h⟩
  · obtain ⟨v,hv,hw⟩ := (he _ hz _).mpr (.inr ⟨i,rfl⟩)
    exact ⟨v,hv,hw ▸ h⟩

variable [Fintype ι] [Nonempty ι]

theorem moving (hf : P.Equilibria F) (z : ℂ) :
    (∃ A, z ∈ P.region A) ↔ ‖z‖ ∈ Ioo 0 R ∧ F z ≠ 0 := by
  rw [P.covered]
  constructor
  · rintro ⟨hr,hv,hh⟩
    exact ⟨hr,fun he => ((hf z hr).mp he).elim hv (fun ⟨i,hi⟩ => hh i hi)⟩
  · rintro ⟨hr,hn⟩
    exact ⟨hr,fun he => hn ((hf z hr).mpr (.inl he)),
      fun i hi => hn ((hf z hr).mpr (.inr ⟨i,hi⟩))⟩

theorem cover (hf : P.Equilibria F) (h0 : F 0 = 0) :
    ∀ z, ‖z‖ < R → F z ≠ 0 → ∃ A, z ∈ P.region A := by
  intro z hz hn
  exact (P.moving hf z).mpr ⟨⟨norm_pos_iff.mpr (fun he => hn (he ▸ h0)), hz⟩,hn⟩

end Fan

theorem fan [Fintype ι] [Nonempty ι] (P : Fan ι R) (hR : 0 < R) (hf : P.Equilibria F) :
    (∀ A, IsOpen (P.region A) ∧ IsConnected (P.region A)) ∧
    Pairwise (fun i j => Disjoint (P.region i) (P.region j)) ∧
    (∀ z, (∃ A, z ∈ P.region A) ↔ ‖z‖ ∈ Ioo 0 R ∧ F z ≠ 0) ∧
    (∀ A, ∃ v : ℝ → ℂ, ContinuousOn v (Ici 0) ∧ (∀ r, 0 ≤ r → ‖v r‖ = 1) ∧
      ∀ z ∈ closure (P.region A), z ≠ 0 → ‖z‖ < R → ¬ On (v ‖z‖) z) :=
  ⟨fun A => ⟨P.region_open A, P.region_connected hR A⟩,
    P.disjoint, P.moving hf, P.excluded⟩

end Plane.Sector
