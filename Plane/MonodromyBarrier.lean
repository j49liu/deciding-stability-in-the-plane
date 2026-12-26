import Plane.MonodromyLift
import Plane.MonodromyCross

/-!
# A single certified arc bounds all smaller first returns

The open slit becomes the interior of a strip. An escaping arc from
a smaller radius and the reference arc would meet in the strip.
Following the common trajectory back to its first departure would
then force the same initial radius.
-/

noncomputable section
namespace Plane.Monodromy
open Evolution Slit Set Filter Topology Real
open scoped ComplexConjugate

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v x y : ℂ} {a r s t T S u R : ℝ}

lemma meet_le (hr : f.Reverses b) (ht : 0 < t)
    (hl : f.live x s) (hl' : f.live y t)
    (ha : ∀ w ∈ Ioo 0 s, ¬ On v (f.run x w))
    (hy : On v y) (he : f.run x s = f.run y t) : s ≤ t := by
  by_contra! h
  have hb := hr.backward_from hl (show t ∈ Icc 0 s from ⟨ht.le,h.le⟩)
  rw [he,(hr.forward y t ht.le hl').2] at hb
  exact ha _ ⟨sub_pos.mpr h,sub_lt_self _ ht⟩ (hb ▸ hy)

lemma meet (hr : f.Reverses b) (hs : 0 < s) (ht : 0 < t)
    (hl : f.live x s) (hl' : f.live y t)
    (ha : ∀ w ∈ Ioo 0 s, ¬ On v (f.run x w))
    (hb : ∀ w ∈ Ioo 0 t, ¬ On v (f.run y w))
    (hx : On v x) (hy : On v y) (he : f.run x s = f.run y t) : x = y := by
  have hst := (meet_le hr ht hl hl' ha hy he).antisymm
    (meet_le hr hs hl' hl hb hx he.symm)
  subst s
  exact (hr.forward _ _ ht.le hl).2.symm.trans
    ((congrArg (fun z => b.run z t) he).trans (hr.forward _ _ ht.le hl').2)

lemma no_early (D : Data f F v a T u) (s : ℝ) (hs : s ∈ Ioo 0 T) :
    ¬ On v (f.run (pt v a) s) := by
  rintro ⟨w,hw,he⟩
  exact D.first s hs w hw he

theorem injective (hr : f.Reverses b) {T P : ℝ → ℝ}
    (h : ∀ r ∈ Ioo 0 a, Data f F v r (T r) (P r)) : InjOn P (Ioo 0 a) := by
  intro s hs t ht he
  have A := h s hs
  have B := h t ht
  have he' := meet hr A.pos B.pos A.live B.live (no_early A) (no_early B)
    ⟨_,hs.1,rfl⟩ ⟨_,ht.1,rfl⟩ (by rw [A.hit,B.hit,he])
  exact (coordinates A.unit _).1.symm.trans
    ((congrArg (proj v) he').trans (coordinates A.unit _).1)

private def lift (v : ℂ) (γ : ℝ → ℂ) (t : ℝ) : ℂ := ⟨‖γ t‖,height v γ t⟩

private lemma lift_cont {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 T))
    (hh : ContinuousOn (height v γ) (Icc 0 T)) :
    ContinuousOn (lift v γ) (Icc 0 T) := by
  have he : lift v γ = fun t => (‖γ t‖:ℂ) + (height v γ t:ℂ)*Complex.I := by
    funext t
    apply Complex.ext <;> simp [lift]
  rw [he]
  exact (Complex.continuous_ofReal.comp_continuousOn hc.norm).add
    ((Complex.continuous_ofReal.comp_continuousOn hh).mul continuousOn_const)

theorem barrier (hr : f.Reverses b) (hd : f.Solves F)
    (D : Data f F v a T u) (hr' : r ∈ Ioo 0 a)
    (hs : 0 < Cycle.speed F v (pt v r)) (hS : 0 ≤ S) (hl : f.live (pt v r) S)
    (hm : ∀ t ∈ Ioo 0 S, ¬ On v (f.run (pt v r) t))
    (he : On v (f.run (pt v r) S) → 0 < Cycle.speed F v (f.run (pt v r) S))
    (hfar : ∀ t ∈ Icc 0 T, ‖f.run (pt v a) t‖ < ‖f.run (pt v r) S‖) : False := by
  let γ := f.run (pt v a)
  let δ := f.run (pt v r)
  have hγ := lift_cont (continuous_run D.live)
    (height_continuous hr hd D.unit D.start D.live D.depart (no_early D)
      (fun _ => by rw [D.hit];exact D.arrive))
  have hδ := lift_cont (continuous_run hl)
    (height_continuous hr hd D.unit hr'.1 hl hs hm he)
  let H (p : ℝ × ℝ) := lift v γ p.1 - lift v δ p.2
  have hH : ContinuousOn H (Icc 0 T ×ˢ Icc 0 S) :=
    (hγ.comp continuous_fst.continuousOn (fun _ hp => hp.1)).sub
      (hδ.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  have h₀ : 0 < (H (0,0)).re := by
    change 0 < ‖f.run (pt v a) 0‖ - ‖f.run (pt v r) 0‖
    rw [f.start,f.start,norm_pt D.unit D.start.le,norm_pt D.unit hr'.1.le]
    exact sub_pos.mpr hr'.2
  have h₁ (s : ℝ) (_ : s ∈ Icc 0 T) : 0 ≤ (H (s,0)).im :=
    sub_nonneg.mpr (show height v δ 0 ≤ height v γ s by
      rw [height,ite_eq_left rfl];exact (band _ _ _).1)
  have h₂ (t : ℝ) (_ : t ∈ Icc 0 S) : (H (0,t)).im ≤ 0 :=
    sub_nonpos.mpr (show height v γ 0 ≤ height v δ t by
      rw [height,ite_eq_left rfl];exact (band _ _ _).1)
  have h₃ (t : ℝ) (_ : t ∈ Icc 0 S) : 0 ≤ (H (T,t)).im :=
    sub_nonneg.mpr (show height v δ t ≤ height v γ T from
      (band v δ t).2.trans_eq (top_height D).symm)
  have h₄ (s : ℝ) (h : s ∈ Icc 0 T) : (H (s,S)).re < 0 :=
    sub_neg.mpr (hfar _ h)
  obtain ⟨s,hs,t,ht,h⟩ := cross D.pos.le hS hH h₀ h₁ h₂ h₃ h₄
  have ho : lift v γ s = lift v δ t := sub_eq_zero.mp h
  have hn : γ s ≠ 0 := hr.nonzero (norm_pos_iff.mp
    (D.start.trans_eq (norm_pt D.unit D.start.le).symm)) hs.1 (live_mono D.live hs)
  have hn' : δ t ≠ 0 := hr.nonzero (norm_pos_iff.mp
    (hr'.1.trans_eq (norm_pt D.unit hr'.1.le).symm)) ht.1 (live_mono hl ht)
  rcases height_eq D.unit hn hn' (congrArg Complex.im ho) (congrArg Complex.re ho) with
    ⟨rfl,rfl⟩|⟨hs',ht',he'⟩
  · exact h₀.ne' (congrArg Complex.re h)
  have hmain := meet hr (hs.1.lt_of_ne hs'.symm) (ht.1.lt_of_ne ht'.symm)
    (live_mono D.live hs) (live_mono hl ht)
    (fun _ h => no_early D _ ⟨h.1,h.2.trans_le hs.2⟩)
    (fun _ h => hm _ ⟨h.1,h.2.trans_le ht.2⟩)
    ⟨_,D.start,rfl⟩ ⟨_,hr'.1,rfl⟩ he'
  exact hr'.2.ne' ((coordinates D.unit _).1.symm.trans
    ((congrArg (proj v) hmain).trans (coordinates D.unit _).1))

end Plane.Monodromy
