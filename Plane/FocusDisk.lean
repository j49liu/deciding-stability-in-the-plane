import Plane.FocusCycles
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphic families on the disk

A solution in the real Banach space of disk algebra functions supplies
a holomorphic family of solutions of a scalar differential equation.
-/

noncomputable section
namespace Plane.Return.Focus.Disk
open Metric Set Topology Filter

abbrev D := ↥(closedBall (0:ℂ) 1)

def clip (z : ℂ) : D := by
  classical
  exact if h : z ∈ closedBall (0:ℂ) 1 then ⟨z,h⟩ else ⟨0,mem_closedBall_self zero_le_one⟩

lemma clip_eq {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : (clip z : ℂ) = z := by
  simp [clip,hz]

def A : Submodule ℝ C(D,ℂ) where
  carrier := {f | DifferentiableOn ℂ (f ∘ clip) (ball (0:ℂ) 1)}
  add_mem' {_ _} hf hg := DifferentiableOn.add hf hg
  zero_mem' := differentiableOn_const _
  smul_mem' c _ h := DifferentiableOn.const_smul h c

theorem closed : IsClosed (A : Set C(D,ℂ)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  have hu := (ContinuousMap.tendsto_iff_tendstoUniformly.mp hg).comp clip
  exact hu.tendstoUniformlyOn.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall hf) isOpen_ball

instance : CompleteSpace A := by
  let : IsClosed (A : Set C(D,ℂ)) := closed
  exact IsClosed.completeSpace_coe

def val (f : A) (z : ℂ) := f.val (clip z)

theorem analytic (f : A) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    AnalyticAt ℂ (val f) z :=
  (show DifferentiableOn ℂ (val f) (ball (0:ℂ) 1) from f.property).analyticAt
    (isOpen_ball.mem_nhds hz)

def cst (x : ℂ) : A := ⟨ContinuousMap.const D x,differentiableOn_const _⟩

def seed (x : ℂ) (r : ℝ) : A :=
  ⟨⟨fun z => x + (r:ℂ) * z.val,by fun_prop⟩,by
    refine (show DifferentiableOn ℂ (fun z : ℂ => x + (r:ℂ)*z) (ball 0 1) from
      by fun_prop).congr fun z hz => ?_
    change x + (r:ℂ) * (clip z).val = _
    rw [clip_eq (ball_subset_closedBall hz)]⟩

lemma seed_mem (x : ℂ) {r : ℝ} (hr : 0 ≤ r) : seed x r ∈ closedBall (cst x) r := by
  change dist (seed x r).val (cst x).val ≤ r
  rw [ContinuousMap.dist_le hr]
  intro z
  change dist (x + (r:ℂ)*z.val) x ≤ r
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
  exact mul_le_of_le_one_right hr (by simpa only [mem_closedBall,dist_zero_right] using z.property)

def ev (z : ℂ) : A →L[ℝ] ℂ := (ContinuousMap.evalCLM ℝ (clip z)).comp A.subtypeL

lemma mem {f : A} {x : ℂ} {r : ℝ} (h : f ∈ closedBall (cst x) r) (z : D) :
    f.val z ∈ closedBall x r :=
  (ContinuousMap.dist_apply_le_dist (f := f.val) (g := (cst x).val) z).trans h

/-- Pointwise application, set to zero when the composition lies
outside the disk algebra. -/
def lift (g : ℂ → ℂ) (f : A) : A := by
  classical
  exact if h : ∃ l : A, ∀ z : D, l.val z = g (f.val z) then h.choose else 0

lemma lift_apply {g : ℂ → ℂ} {f : A} (h : ∀ z : D, AnalyticAt ℂ g (f.val z)) (z : D) :
    (lift g f).val z = g (f.val z) := by
  have hc : Continuous (g ∘ f.val) := continuous_iff_continuousAt.mpr
    fun x => (h x).continuousAt.comp (f.val.continuous.continuousAt)
  have hd : DifferentiableOn ℂ (g ∘ val f) (ball (0:ℂ) 1) := by
    intro x hx
    have hh : AnalyticAt ℂ g (val f x) := h (clip x)
    exact (hh.comp (analytic f x hx)).differentiableAt.differentiableWithinAt
  have hh : ∃ l : A, ∀ z : D, l.val z = g (f.val z) :=
    ⟨⟨⟨_,hc⟩,hd⟩,fun _ => rfl⟩
  rw [lift,dite_eq_left hh]
  exact hh.choose_spec z

end Plane.Return.Focus.Disk
