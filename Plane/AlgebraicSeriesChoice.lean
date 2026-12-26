import Plane.AlgebraicSeriesClip
import Plane.SlitSelect

/-! # Selecting a single effective radius and majorant for each germ -/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler Euler.Net ChooseRay Focal.Exact

abbrev Selection := ℕ × ℕ × ℕ → Prop

def Picks (V : Selection) (e d C : ℕ) := ∀ k L, V (e,k,L) ↔ k = d ∧ L = C

structure Ready (g : Isolates.Graph) (V : Selection) (e d C : ℕ) (A : Index → Pt)
    (F : Pt → Pt) : Prop extends Coefficients g e A where
  zero : F 0 = 0
  represents : ∀ z, ‖z‖ ≤ rad d → HasSum (term A z) (F z)
  majorant : Majorant A (rad d) C
  picks : Picks V e d C

variable {g : Isolates.Graph} {u : Disk} {D : ℕ → Prop} {G : ℕ → Pt → Pt}

theorem select (hg : Isolates.Enumerable g) (hu : Disk.Enumerable u)
    (h : ∀ e, D e → ∃ A, Germ g u e A (G e)) :
    ∃ (V : Selection) (d C : ℕ → ℕ), REPred V ∧
      ∀ e, D e → ∃ A, Ready g V e (d e) (C e) A (G e) := by
  let P (z : ℕ × ℕ × ℕ × ℕ) := u z.1 z.2.1 z.2.2.1 ∧ Box g z.1 z.2.2.1 z.2.2.2
  have hp : REPred P := by
    have hq := Primrec.snd (α := ℕ) (β := ℕ × ℕ × ℕ)
    have hn := Primrec.fst.comp (Primrec.snd.comp hq)
    unfold Disk.Enumerable at hu
    have ha := Euler.pre hu (Primrec.fst.pair ((Primrec.fst.comp hq).pair hn))
    exact both ha (box_re hg .fst hn (Primrec.snd.comp (Primrec.snd.comp hq)))
  have hD (e : ℕ) (he : D e) : ∃ k, P (e,k) := by
    obtain ⟨A,hA⟩ := h e he
    obtain ⟨d,N,hN⟩ := hA.stop
    obtain ⟨M,hM⟩ := hA.box N
    exact ⟨(d,N,M),hN,hM⟩
  obtain ⟨w,T,hw,ht,hT,hs⟩ := Slit.test_search hp hD
  obtain ⟨m,hm,B,hB,heq⟩ := Slit.minimal ht hT
  let choose (n : ℕ) := ((w n).1,(w n).2.1*(w n).2.1*(w n).2.2+1)
  have hc : Primrec choose := by
    have hn := Primrec.fst.comp (Primrec.snd.comp hw)
    exact (Primrec.fst.comp hw).pair (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hn hn)
        (Primrec.snd.comp (Primrec.snd.comp hw))))
  let V (z : ℕ × ℕ × ℕ) := ∃ n, B (z.1,n) ∧ z.2 = choose n
  have hv : REPred V := by
    unfold V
    apply enum_exists
    have hb := Euler.pre hB ((Primrec.fst.comp
      (Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ))).pair .snd)
    exact both hb (Primrec.eq.comp (Primrec.snd.comp .fst) (hc.comp .snd)).computablePred.to_re
  refine ⟨V,fun e => (choose (m e)).1,fun e => (choose (m e)).2,hv,fun e he => ?_⟩
  obtain ⟨A,hA⟩ := h e he
  have hP := hs e _ (hm e he)
  obtain ⟨hu',hs'⟩ := hA.valid _ _ hP.1
  refine ⟨A,hA.toCoefficients,hA.zero,hs',hA.majorant hP.2 hu',fun k L => ?_⟩
  simp [V,heq e he,Prod.ext_iff]

variable {V : Selection} {e d C : ℕ} {A : Index → Pt} {F : Pt → Pt}

def radii (V : Selection) (z : ℕ × ℕ) := ∃ w : ℕ × ℕ, V (z.1,w) ∧ z.2 = halfIndex w.1

def estimates (V : Selection) : Tails := fun e k j B =>
  ∃ w : ℕ × ℕ, V (e,w) ∧ j = halfIndex w.1 ∧ B = w.2 * (w.1+1)^(k+1)

theorem half_pr : Primrec halfIndex := Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)

theorem radii_re (hv : REPred V) : REPred (radii V) := by
  unfold radii
  apply enum_exists
  have hz := Primrec.fst (α := ℕ × ℕ) (β := ℕ × ℕ)
  have hh := Euler.pre hv ((Primrec.fst.comp hz).pair .snd)
  exact both hh (Primrec.eq.comp (Primrec.snd.comp hz)
    (half_pr.comp (Primrec.fst.comp .snd))).computablePred.to_re

theorem estimates_re (hv : REPred V) : Tails.Enumerable (estimates V) := by
  unfold Tails.Enumerable estimates
  apply enum_exists
  have hz := Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ × ℕ)
  have hk := Primrec.fst.comp (Primrec.snd.comp hz)
  have hq := Primrec.snd.comp (Primrec.snd.comp hz)
  have hh := Euler.pre hv ((Primrec.fst.comp hz).pair .snd)
  have hd := Primrec.fst.comp (Primrec.snd (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ × ℕ))
  have hj := Primrec.eq.comp (Primrec.fst.comp hq) (half_pr.comp hd)
  have hc := Primrec.eq.comp (Primrec.snd.comp hq)
    (Primrec.nat_mul.comp (Primrec.snd.comp .snd)
      (Series.pow_pr.comp (Primrec.succ.comp hd) (Primrec.succ.comp hk)))
  exact both hh (both hj.computablePred.to_re hc.computablePred.to_re)

theorem Ready.radius (h : Ready g V e d C A F) (j : ℕ) :
    radii V (e,j) ↔ j = halfIndex d := by
  constructor
  · rintro ⟨⟨k,L⟩,hv,hj⟩
    exact hj.trans (congrArg halfIndex ((h.picks k L).mp hv).1)
  · exact fun hj => ⟨(d,C),(h.picks d C).mpr ⟨rfl,rfl⟩,hj⟩

theorem Ready.program (h : Ready g V e d C A F) :
    Isolates.Program algebraicNames.val g e (F ∘ clip d) (series A) := by
  have hz : ‖(0:Pt)‖ < rad (halfIndex d) := by simpa using rad_pos (halfIndex d)
  refine ⟨by rw [Function.comp_apply,clip_eq hz.le,h.zero],
    (h.majorant.expansion (rad_pos d) h.represents).congr ?_,h.get,h.exact⟩
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz] with z hz
  exact congrArg F (clip_eq hz.le).symm

theorem Ready.bounds (h : Ready g V e d C A F) :
    Tails.Bounds (estimates V) e (F ∘ clip d) (series A) := by
  constructor
  · intro k
    exact ⟨_,_,(d,C),(h.picks d C).mpr ⟨rfl,rfl⟩,rfl,rfl⟩
  · rintro k _ _ ⟨⟨j,B⟩,hv,rfl,rfl⟩ z hz
    obtain ⟨rfl,rfl⟩ := (h.picks j B).mp hv
    rw [Function.comp_apply,clip_eq hz]
    have ht := hz.trans (rad_anti (show j ≤ halfIndex j by unfold halfIndex;omega))
    refine (h.majorant.remainder (rad_pos _) ht (h.represents z ht) (k+1)).trans_eq ?_
    dsimp only
    rw [rad,div_eq_mul_inv,inv_div,div_one,mul_pow]
    push_cast
    ring

end Plane.AlgebraicSeries
