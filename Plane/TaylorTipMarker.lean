import Plane.TaylorShear
import Plane.TaylorJumpRules
import Plane.ShearLeaf

/-!
# Detecting a marked chart from two Taylor programs

A nonzero coefficient gives a finite witness that a selected component
is nonzero as a germ. On a graph, we apply this test to the first
component of the shear of each vertical derivative.
-/
noncomputable section
namespace Plane.Foliate.TaylorTip
open Euler Euler.Net Filter Topology AlgebraicSeries
open Resolve (Expansion Jet GermMap)
open BlowupJet (machine machine_re)
open Focal.Exact (algebraicNames Known)
open Jump (Semi)

def Entry (e : ℕ) (i : Fin 2) (u v : ℕ) :=
  ∃ c, machine e u v c ∧ vector c i ≠ 0

def Detected (e h : ℕ) (i : Fin 2) (m : ℕ) (l : Fin 2) (j : ℕ) :=
  ∃ u, Entry (TaylorShear.recode (TaylorShear.deriv e l j) h i m) 0 u 0

def Failure (e h : ℕ) (i : Fin 2) (m k : ℕ) :=
  ∃ j, j < k ∧ (Detected e h i m 0 j ∨ Detected e h i m 1 j)

def Marker (h : ℕ) (i : Fin 2) (m : ℕ) :=
  0 < m ∧ Entry h i 0 m ∧ ¬ Entry h i 0 (m-1) ∧ ¬ Failure h h i m m

section
variable {α : Type} [Primcodable α] {e h u v m k j : α → ℕ} {i : α → Fin 2}

theorem entry_re (he : Primrec e) (hi : Primrec i) (hu : Primrec u) (hv : Primrec v) :
    REPred (fun x => Entry (e x) (i x) (u x) (v x)) := by
  apply enum_exists
  have hm := machine_re
  unfold Isolates.Enumerable at hm
  apply both (Euler.pre hm ((he.comp .fst).pair ((hu.comp .fst).pair ((hv.comp .fst).pair .snd))))
  have hc : algebraicNames.Known (fun p : α × Isolates.Coeff => vector p.2 (i p.1)) := by
    have hb := Primrec.eq.comp (hi.comp (Primrec.fst (β := Isolates.Coeff))) (.const 0)
    obtain ⟨d,hd,hd'⟩ := Known.ite hb (Known.code algebraicNames (Primrec.fst.comp .snd))
      (Known.code algebraicNames (Primrec.snd.comp .snd))
    refine ⟨d,hd,fun p => ?_⟩
    simp only [hd']
    generalize i p.1 = l
    fin_cases l <;> simp [vector]
  exact BlowupJet.Eigen.ne_re hc (Known.zero _)

theorem detected_re (he : Primrec e) (hh : Primrec h) (hi : Primrec i) (hm : Primrec m)
    (l : Fin 2) (hj : Primrec j) :
    REPred (fun x => Detected (e x) (h x) (i x) (m x) l (j x)) := by
  apply enum_exists
  have hd := TaylorShear.recode_pr (TaylorShear.deriv_pr he (.const l) hj) hh hi hm
  exact entry_re (hd.comp .fst) (.const 0) .snd (.const 0)

theorem failure_re (he : Primrec e) (hh : Primrec h) (hi : Primrec i) (hm : Primrec m)
    (hk : Primrec k) : REPred (fun x => Failure (e x) (h x) (i x) (m x) (k x)) := by
  apply enum_exists
  apply both (Primrec.nat_lt.comp .snd (hk.comp .fst)).computablePred.to_re
  have hd (l : Fin 2) := detected_re (he.comp (Primrec.fst (β := ℕ))) (hh.comp .fst)
    (hi.comp .fst) (hm.comp .fst) l .snd
  exact either (hd 0) (hd 1)

theorem marker_semi : Semi (fun z : ℕ × Fin 2 × ℕ => Marker z.1 z.2.1 z.2.2) := by
  have hh := Primrec.fst (α := ℕ) (β := Fin 2 × ℕ)
  have hs := Primrec.snd (α := ℕ) (β := Fin 2 × ℕ)
  have hi := Primrec.fst.comp hs
  have hm := Primrec.snd.comp hs
  exact (Semi.of_re (Primrec.nat_lt.comp (.const 0) hm).computablePred.to_re).both
    ((Semi.of_re (entry_re hh hi (.const 0) hm)).both
      ((Semi.of_not_re (entry_re hh hi (.const 0) (Primrec.nat_sub.comp hm (.const 1)))).both
        (Semi.of_not_re (failure_re hh hh hi hm hm))))
end

variable {e h : ℕ} {A B : Jet} {F H : GermMap}

theorem entry_iff (he : Coefficients machine e A) (i : Fin 2) (u v : ℕ) :
    Entry e i u v ↔ A (u,v) i ≠ 0 := by
  constructor
  · rintro ⟨c,hc,hn⟩
    rwa [← he.exactCoeff _ _ _ hc]
  intro hn
  obtain ⟨c,hc⟩ := he.get u v
  exact ⟨c,hc,by rwa [he.exactCoeff _ _ _ hc]⟩

private theorem horizontal (hf : Expansion A F) :
    (∀ u, A (u,0) 0 = 0) ↔ ∀ᶠ x in 𝓝 (0:ℝ), F ![x,0] 0 = 0 := by
  have ha : AnalyticAt ℝ (fun x => F ![x,0] 0) 0 :=
    by simpa [Chain.ray] using (Chain.ray_series hf 0 0).analyticAt
  rw [← Branch.jet_zero ha,PowerSeries.ext_iff]
  apply forall_congr'
  intro u
  have hd := Chain.ray_deriv hf 0 0 u
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))] at hd
  · simp [Chain.ray] at hd
    rw [Branch.jet_coeff,map_zero,hd,mul_div_cancel_left₀ _ (by positivity)]
  intro j _ hj
  simp [zero_pow hj]

section
variable {m : ℕ} {i : Fin 2} {ψ : ℝ → ℝ}

theorem detected_iff (he : Coefficients machine e A) (hf : Expansion A F)
    (hh : Coefficients machine h B) (hb : Expansion B H)
    (hm : 0 < m) (hi : B (0,m) i ≠ 0)
    (ha : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) (hs : TaylorShear.Solves H i m ψ)
    (l : Fin 2) (j : ℕ) :
    ¬ Detected e h i m l j ↔ ∀ᶠ x in 𝓝 (0:ℝ), Resolve.along F l j ψ x = 0 := by
  have hd := TaylorShear.vertical_analytic hf l j
  obtain ⟨J,hJ⟩ := BlowupLift.Taylor.of_analytic hd
  obtain ⟨C,hC⟩ := BlowupLift.Taylor.of_analytic (sheared_analytic hd ha hz)
  have hc := TaylorShear.coefficients (TaylorShear.deriv_coeff he hf hJ) hJ hh hb hm hi ha hz hs hC
  simp only [Detected,not_exists,entry_iff hc,not_ne_iff,horizontal hC]
  simp [sheared,shear,TaylorShear.vertical,Resolve.along]

theorem failure_iff (he : Coefficients machine e A) (hf : Expansion A F)
    (hh : Coefficients machine h B) (hb : Expansion B H)
    (hm : 0 < m) (hi : B (0,m) i ≠ 0)
    (ha : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) (hs : TaylorShear.Solves H i m ψ)
    (k : ℕ) : ¬ Failure e h i m k ↔ Route.Vanishing F ψ k := by
  simp only [Failure,not_exists,not_and,not_or,detected_iff he hf hh hb hm hi ha hz hs]
  constructor
  · intro hv l j hj
    fin_cases l
    · exact (hv j hj).1
    exact (hv j hj).2
  exact fun hv j hj => ⟨hv 0 j hj,hv 1 j hj⟩

end

theorem marker_iff (hh : Coefficients machine h B) (hb : Expansion B H) (i : Fin 2) (m : ℕ) :
    Marker h i m ↔ B (0,m) i ≠ 0 ∧ ∃ ψ, Resolve.Mark B H m ψ := by
  simp only [Marker,entry_iff hh,not_ne_iff]
  constructor
  · rintro ⟨hm,hi,hz,hf⟩
    obtain ⟨φ,ha,h₀,hs⟩ := TaylorShear.solve_jet hb hm hi hz
    exact ⟨hi,φ,hm,fun he => hi (congrFun he i),ha,h₀,
      (failure_iff hh hb hh hb hm hi ha h₀ hs m).mp hf⟩
  rintro ⟨hi,φ,hφ⟩
  have hs : TaylorShear.Solves H i m φ := hφ.vanish i _ (by have := hφ.pos; omega)
  refine ⟨hφ.pos,hi,?_,(failure_iff hh hb hh hb hφ.pos hi hφ.analytic hφ.zero hs m).mpr hφ.vanish⟩
  have hv := hs.self_of_nhds
  rw [Resolve.along,hφ.zero,hb.axis_deriv] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by positivity)

end Plane.Foliate.TaylorTip
