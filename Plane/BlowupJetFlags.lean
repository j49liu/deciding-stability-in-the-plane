import Plane.BlowupJetAdapted
import Plane.BlowupAnalyticContacts

/-!
# Carrying the branch labels through one centered blow-up

The new branch is classified by its exceptional polynomial. At a corner
the strict transform keeps the invariance label of its parent.
-/
noncomputable section
namespace Plane.BlowupJet.Eigen
open AlgebraicSeries Euler Euler.Net Filter Topology
open Focal.Exact (algebraicNames)

variable {s : Bool} {F G : LocalMap} {m : ℕ}

theorem inherited (hg : ContinuousAt G 0)
    (he : ∀ᶠ z in 𝓝 (0:Pt), adj s 0 z (F (chart s 0 z)) = z 0 ^ m • G z) :
    InvY G ↔ (if s then InvX F else InvY F) := by
  let H := fun u : ℝ => F (chart s 0 ![u,0]) (second s)
  have ht : Tendsto (fun u : ℝ => (![u,0] : Pt)) (𝓝 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_id
    · exact tendsto_const_nhds
  have ha : ∀ᶠ u in 𝓝 (0:ℝ), sign s * H u = u ^ m * G ![u,0] 1 := by
    filter_upwards [ht.eventually he] with u hu
    simpa [H,adj] using congrFun hu 1
  have hb : (if s then InvX F else InvY F) ↔ ∀ᶠ u in 𝓝 (0:ℝ), H u = 0 := by
    cases s <;> simp [InvX,InvY,H,chart,second]
  rw [hb]
  constructor
  · intro h
    filter_upwards [ha,h] with u hu hh
    exact (mul_eq_zero.mp (hu.trans (by rw [hh,mul_zero]))).resolve_left (sign_ne s)
  · intro h
    have hp : ∀ᶠ u in 𝓝[≠] (0:ℝ), G ![u,0] 1 = 0 := by
      filter_upwards [ha.filter_mono nhdsWithin_le_nhds,h.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with u hu hh hne
      exact (mul_eq_zero.mp (hu.symm.trans (by rw [hh,mul_zero]))).resolve_left (pow_ne_zero m hne)
    have hu := ((tendsto_pi_nhds.mp (hg.tendsto.comp ht)) 1).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have h0 : G 0 1 = 0 := tendsto_nhds_unique hu (tendsto_const_nhds.congr' (hp.mono fun _ h' => h'.symm))
    filter_upwards [ha,h] with u hu hh
    by_cases hne : u = 0
    · subst u
      rw [show (![0,0] : Pt) = 0 by funext i;fin_cases i <;> rfl]
      exact h0
    exact (mul_eq_zero.mp (hu.symm.trans (by rw [hh,mul_zero]))).resolve_left (pow_ne_zero m hne)

def New (s : Bool) (e : ℕ) (x : Bool) := ∃ m w, Axis.Cover s e m x w

theorem new_re {α : Type} [Primcodable α] {e : α → ℕ} {x : α → Bool}
    (he : Primrec e) (hx : Primrec x) (s : Bool) :
    REPred (fun i => New s (e i) (x i)) := by
  unfold New
  apply enum_exists
  apply enum_exists
  exact Axis.cover_re (he.comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst)
    (hx.comp (Primrec.fst.comp .fst)) .snd s

variable {e c : ℕ} {A : JetData}

theorem new_exists (h : Represents e A F) (s : Bool) : ∃ x, New s e x := by
  obtain ⟨m,x,w,hw⟩ := Axis.cover_exists h.1 h.2.1 s
  exact ⟨x,m,w,hw⟩

theorem New.correct {x : Bool} (hx : New s e x) (h : Represents e A F)
    (hm : Leading m (numerator s (algebraicNames.val c) A))
    (hs : ∀ᶠ z in 𝓝 (0:Pt),
      HasSum (term (divide m (numerator s (algebraicNames.val c) A)) z) (G z)) :
    x = true ↔ InvX G := by
  obtain ⟨n,w,hw⟩ := hx
  obtain rfl := hm.unique ((hw.spec h.1).1 _)
  exact (hw.local_spec h.1 hs).1

end Plane.BlowupJet.Eigen
