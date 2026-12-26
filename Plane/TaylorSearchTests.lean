import Plane.TaylorSearch
import Plane.TaylorJump
import Plane.FoliateStability
import Plane.SectorOriginal
import Plane.SectorField
import Plane.ArmQueryJet
import Plane.MarkDecision

/-!
# Characteristic tests without an isolation promise

The zero Taylor series requires a separate answer. A nonzero entry
enables the signed search, and its absence gives a negative answer.
Combining these certificates uses the same halting oracle.
-/
noncomputable section
namespace Plane.AlgebraicSeries.Guess
open Euler Euler.Net Filter Topology Foliate
open BlowupJet (query Nonzero query_nonzero)
open Jump (Semi)

variable {g : Isolates.Graph} {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}

def HasEntry (g : Isolates.Graph) (e : ℕ) := ∃ i j, query g Nonzero e i j

theorem hasEntry_re (hg : Isolates.Enumerable g) : REPred (HasEntry g) := by
  apply enum_exists
  apply enum_exists
  exact BlowupJet.query_re hg BlowupJet.nonzero_re (Primrec.fst.comp .fst)
    (Primrec.snd.comp .fst) .snd

theorem hasEntry_iff {A : Resolve.Jet} {e : ℕ} (he : Coefficients g e A) :
    HasEntry g e ↔ A ≠ 0 := by
  simp only [HasEntry,query_nonzero he]
  constructor
  · rintro ⟨i,j,hn⟩ h
    exact hn (congrFun h (i,j))
  intro hn
  by_contra! hh
  exact hn (funext fun p => hh p.1 p.2)

private theorem zero_no_characteristic {X : ℂ → ℂ}
    (hf : Resolve.Expansion 0 (pointField X)) (hz : X 0 = 0) : ¬ Characteristic X := by
  have he : X =ᶠ[𝓝 0] 0 := Chain.Arm.point_zero.mp (Chain.zero_expansion.mp hf)
  have ha : AnalyticAt ℝ (-X) 0 := (analyticAt_const.congr he.symm).neg
  have h₀ : (-X) 0 = 0 := by simp [hz]
  intro hc
  exact Sector.outgoing_original ha h₀ (by simpa using hc)
    (Sector.stable_zero ha h₀ (by simpa using he.neg))

theorem characteristic_semi (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e))) (z : Bool) :
    Upper Semi D (fun e => answer z (Characteristic (V e))) := by
  obtain ⟨P,hp,hs⟩ := TaylorSearch.search z
  have ht := hp.pre (BlowupJet.compile_pr hg)
  have hu : Semi (fun e => if z then HasEntry g e ∧ P (BlowupJet.compile hg e)
      else ¬ HasEntry g e ∨ P (BlowupJet.compile hg e)) := by
    cases z
    · exact (Semi.of_not_re (hasEntry_re hg)).either ht
    exact (Semi.of_re (hasEntry_re hg)).both ht
  refine ⟨_,hu,fun e he => ?_⟩
  obtain ⟨A,hA⟩ := h e he
  rw [hasEntry_iff hA.toCoefficients]
  by_cases hn : A = 0
  · subst A
    have hx := zero_no_characteristic hA.represents (by simpa [pointField] using hA.zero)
    cases z <;> simp [answer,hx]
  have hm := hs ((BlowupJet.recode hg).mpr hA.toCoefficients) hA.represents hA.zero hn
  rw [complexify_point] at hm
  cases z <;> simp [hn,hm]

theorem all_characteristic_test (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e))) :
    Test D (fun e => Characteristic (V e)) :=
  Jump.test (characteristic_semi hg h true) (characteristic_semi hg h false)

theorem all_characteristic_tests (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e))) :
    Test D (fun e => Characteristic (-V e)) ∧ Test D (fun e => Characteristic (V e)) :=
  ⟨all_characteristic_test (V := fun e => -V e) (reverseGraph_re hg) (time_reversal h),
    all_characteristic_test hg h⟩

end Plane.AlgebraicSeries.Guess
