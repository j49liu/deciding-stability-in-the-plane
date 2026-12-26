import Plane.TaylorAsk
import Plane.TaylorArmRE
import Plane.TaylorArmClause
import Plane.TaylorSearchTests

/-! # Deciding the boundary obstruction relative to the halting problem -/
noncomputable section
namespace Plane.Foliate.TaylorArm
open Euler.Net Filter Topology AlgebraicSeries
open Escape (coords)
open Resolve.Arm.Ask.Taylor (ask ask_iff ask_semi)
open BlowupJet (machine)
open Jump (Semi)

def check (z : Bool) (e s m : ℕ) :=
  if z then ∃ n, n < m ∧ ask true (e,clause e s n)
  else ∀ n < m, ask false (e,clause e s n)

def attempt (z : Bool) (e : ℕ) :=
  ∃ p : ℕ × ℕ, Pick e p.1 p.2 ∧ check z e p.1 p.2

theorem attempt_semi (z : Bool) : Semi (attempt z) := by
  apply Semi.exists
  apply Semi.both (Semi.of_re pick_re)
  have h := Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ)
  have he := Primrec.fst.comp h
  have hs := Primrec.fst.comp (Primrec.snd.comp h)
  have hm := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
  have hh (b : Bool) := (ask_semi b).pre (he.pair (clause_pr he hs .snd))
  cases z
  · apply Semi.all hm
    exact hh false
  apply Semi.exists
  exact (Semi.of_re (Primrec.nat_lt.comp .snd (hm.comp .fst)).computablePred.to_re).both (hh true)

variable {A : Resolve.Jet} {X : ℂ → ℂ} {e s m : ℕ}

theorem accumulates_iff :
    Sector.Accumulates X (Chain.slope s) m ↔
    ∃ n, n < m ∧ ∃ᶠ x in 𝓝[≠] (0:Pt), pointField X x = 0 ∧ Condition X s n x := by
  have ht : Tendsto coords (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa using (coords.continuousAt (x := 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with z hz using mt coords.map_eq_zero_iff.mp hz
  have hu : Tendsto coords.symm (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa using (coords.symm.continuousAt (x := 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with z hz using mt coords.symm.map_eq_zero_iff.mp hz
  constructor
  · intro h
    by_contra! hn
    have ha : ∀ᶠ x in 𝓝[≠] (0:Pt), ∀ n < m,
        ¬ (pointField X x = 0 ∧ Condition X s n x) := by
      apply (eventually_all_finite (Set.finite_Iio m)).mpr
      intro n hnm
      simpa [not_and] using hn n hnm
    obtain ⟨z,⟨hz,n,hn,hc⟩,hp⟩ := (h.and_eventually (ht.eventually ha)).exists
    apply hp n hn
    simpa [Condition,hz] using hc
  rintro ⟨n,hn,h⟩
  apply hu.frequently (p := fun z => X z = 0 ∧ Sector.JetTest X (Chain.slope s) m z)
  exact h.mono fun _ he => ⟨coords.map_eq_zero_iff.mp he.1,n,hn,he.2⟩


theorem check_iff (he : Coefficients machine e A) (hf : Resolve.Expansion A (pointField X))
    (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : A ≠ 0) (hp : Pick e s m) (z : Bool) :
    check z e s m ↔ answer z (Sector.ArmTest X) := by
  have hu : ¬ X =ᶠ[𝓝 0] 0 := by
    intro hx
    exact hn (ShearJet.expansion_unique hf (Chain.zero_expansion.mpr (Chain.Arm.point_zero.mpr hx)))
  have hd := (pick_iff (jet_correct he hf ha s m)).mp hp
  rw [Sector.jet_iff ha hz hu hd,accumulates_iff]
  cases z <;> simp [check,answer,fun n => ask_iff he hf hn (clause_correct he hf ha s n)]

theorem attempt_iff (he : Coefficients machine e A) (hf : Resolve.Expansion A (pointField X))
    (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : A ≠ 0) (z : Bool) :
    attempt z e ↔ answer z (Sector.ArmTest X) := by
  constructor
  · rintro ⟨⟨s,m⟩,hp,h⟩
    exact (check_iff he hf ha hz hn hp z).mp h
  obtain ⟨s,m,hd⟩ := pick hf ha hn
  have hp := (pick_iff (jet_correct he hf ha s m)).mpr hd
  exact fun h => ⟨(s,m),hp,(check_iff he hf ha hz hn hp z).mpr h⟩

end Plane.Foliate.TaylorArm
