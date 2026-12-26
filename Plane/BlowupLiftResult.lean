import Plane.BlowupLiftProject
import Plane.AlgebraicMonodromy

/-!
# Characteristics and successive maximally divided lifts

Only the final field needs an orbit witness in the recursive test.
Intermediate arcs and multipliers are obtained by projection. The sign
of the product of the changes of speed is tested in the original chart.
-/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology Euler.Net AlgebraicSeries

variable {z q : ℝ → ℂ} {F G : ℂ → ℂ} {a b : ℝ → ℝ} {A : Index → Pt}

theorem Arc.characteristic (h : Arc F z a) (hd : Directed z) (hz : F 0 = 0)
    (ha : ∀ᶠ t in atTop, 0 < a t) : Characteristic F := by
  obtain ⟨S,hS,hh⟩ := h.retime hz ha
  obtain ⟨w,hw,ht⟩ := hd
  refine ⟨_,w,hw,hh.limit,ht.comp hS,?_⟩
  filter_upwards [hh.regular] with t ht
  exact ⟨ht.1,by simpa only [one_smul] using ht.2.2.2⟩

theorem characteristic_iff (h : AnalyticAt ℝ F 0) (hz : F 0 = 0) :
    Characteristic F ↔ ∃ z a, Arc F z a ∧ Directed z ∧ ∀ᶠ t in atTop, 0 < a t := by
  constructor
  · rintro ⟨z,w,hw,ht,hd,hr⟩
    refine ⟨z,fun _ => 1,⟨h,ht,?_⟩,⟨w,hw,hd⟩,Eventually.of_forall fun _ => one_pos⟩
    filter_upwards [hr] with t ht
    exact ⟨ht.1,one_ne_zero,continuousAt_const,by simpa only [one_smul] using ht.2⟩
  rintro ⟨z,a,hh,hd,ha⟩
  exact hh.characteristic hd hz ha

private theorem tail_eq {V : Type*} {f g : ℝ → V} (h : f =ᶠ[atTop] g) :
    ∀ᶠ t in atTop, f =ᶠ[𝓝 t] g := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop T] with t ht
  exact (lt_mem_nhds ht).mono fun _ h => hT _ h.le

theorem Arc.congr (h : Arc F z a) (he : z =ᶠ[atTop] q) (ha : a =ᶠ[atTop] b) :
    Arc F q b := by
  refine ⟨h.analytic,h.limit.congr' he,?_⟩
  filter_upwards [h.regular,tail_eq he,tail_eq ha] with t ht he ha
  refine ⟨by rw [← he.eq_of_nhds]; exact ht.1,?_,?_,?_⟩
  · rw [← ha.eq_of_nhds]; exact ht.2.1
  · exact ht.2.2.1.congr ha
  rw [← ha.eq_of_nhds,← he.eq_of_nhds]
  exact ht.2.2.2.congr_of_eventuallyEq he.symm

theorem Directed.congr (h : Directed z) (he : z =ᶠ[atTop] q) : Directed q := by
  obtain ⟨w,hw,ht⟩ := h
  exact ⟨w,hw,ht.congr' (he.mono fun _ h => congrArg NormedSpace.normalize h)⟩

def Through : ℕ → (Index → Pt) → (ℂ → ℂ) → (ℝ → ℂ) → (ℝ → ℝ) → Prop
  | 0, _, F, z, a => Arc F z a ∧ Directed z
  | n+1, A, F, z, a =>
    ∃ (p : Chart) (m : ℕ) (G : ℂ → ℂ) (q : ℝ → ℂ) (b : ℝ → ℝ),
      BlowupJet.Leading m (BlowupJet.numerator p.swap p.center A) ∧
      Named (child A p m) G ∧ Divided p m F G ∧
      (∀ᶠ t in atTop, (q t).re ≠ 0) ∧ (p.project ∘ q) =ᶠ[atTop] z ∧
      projectWeight p m q b =ᶠ[atTop] a ∧ Through n (child A p m) G q b

theorem through_iff (n : ℕ) (hF : Named A F) (ha : A ≠ 0) :
    Through n A F z a ↔ Arc F z a ∧ Directed z := by
  induction n generalizing A F z a with
  | zero => rfl
  | succ n ih =>
    have child_ne (p : Chart) (m : ℕ)
        (hm : BlowupJet.Leading m (BlowupJet.numerator p.swap p.center A)) :
        child A p m ≠ 0 := by
      obtain ⟨j,hj⟩ := hm.divide
      exact fun h => hj (congrFun h (0,j))
    constructor
    · rintro ⟨p,m,G,q,b,hm,hg,hden,hx,hp,hs,ht⟩
      have hh := ((ih hg (child_ne p m hm)).mp ht).1
      exact ⟨(hh.project hF.analytic hden hx).congr hp hs,
        (p.project_direction hh.limit hh.cont hx).congr hp⟩
    rintro ⟨h,hd⟩
    obtain ⟨p,hp⟩ := h.meets hd
    obtain ⟨m,G,hm,hg,hden,hh,hd'⟩ := h.maximal hp hF ha
    exact ⟨p,m,G,_,_,hm,hg,hden,hp.1,hp.projection,recover_weight p m hp a,
      (ih hg (child_ne p m hm)).mpr ⟨hh,hd'⟩⟩

/-- A finite sequence of maximal divisions preserves the characteristic
test. The same statement for the negative field tests outgoing arcs. -/
theorem characteristic_lift (n : ℕ) (hF : Named A F) (ha : A ≠ 0) (hz : F 0 = 0) :
    Characteristic F ↔
      ∃ z a, Through n A F z a ∧ ∀ᶠ t in atTop, 0 < a t := by
  simp only [through_iff n hF ha, and_assoc,characteristic_iff hF.analytic hz]

end Plane.BlowupLift
