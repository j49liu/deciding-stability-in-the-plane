import Plane.Complete
import Plane.JetProgram
import Plane.ReturnDouble

/-! # Global stability with supplied inner and outer radii

Only the label zero can be absent. The resulting orbit, if present,
is the unit circle. The entry time below is uniform over each initial disk.
-/
noncomputable section
namespace Plane.Interpolation.Outer
open Plane.ODE Set

def labels (e n : ℕ) := n ≠ 0 ∨ Scalar.Machine.Predicate e

theorem labels_enumerable : Scalar.Enumerable labels := by
  let T (p : ℕ × ℕ) (s : ℕ) := p.2 ≠ 0 ∨ Scalar.Machine.BoundedTrace p.1 s
  have hT : PrimrecRel T :=
    PrimrecPred.or (PrimrecPred.not (Primrec.eq.comp (Primrec.snd.comp .fst) (.const 0)))
      (Scalar.Machine.boundedTrace_primrecRel.comp (Primrec.fst.comp .fst) .snd)
  apply (Scalar.exists_re (P := T) (PrimrecPred.computablePred hT)).of_eq
  intro p
  simp [T,labels,Scalar.Machine.predicate_iff_exists_bound,exists_or]

variable (w : Schedule labels) (e : ℕ)

theorem gas_iff_predicate : GAS (vector w e) ↔ Scalar.Machine.Predicate e := by
  rw [vector,gas_iff]
  exact ⟨fun h => (h 0).resolve_left (by simp),fun h _ => Or.inr h⟩

theorem gas_complete : Index.Complete REPred (fun i => GAS (vector w i)) ∧
    ¬ ComputablePred (fun i => GAS (vector w i)) := by
  rw [show (fun i => GAS (vector w i)) = Scalar.Machine.Predicate from
    funext fun i => propext (gas_iff_predicate w i)]
  exact ⟨⟨Scalar.Machine.predicate_re,fun _ h => Scalar.Machine.predicate_re_complete.2 h⟩,
    Scalar.Machine.predicate_not_computable⟩

theorem only_zero {s : ℝ} (hs : 0 < s) :
    profile w e s = 0 ↔ s = 1 ∧ ¬ Scalar.Machine.Predicate e := by
  rw [zeros w e hs]
  constructor
  · rintro ⟨n,hn,he⟩
    have h : n = 0 := of_not_not fun h => he (.inl h)
    exact ⟨by simpa [h] using hn,fun h => he (.inr h)⟩
  · rintro ⟨rfl,he⟩
    exact ⟨0,by norm_num,by simp [labels,he]⟩

theorem unit_circle {z : ℂ} (hz : z ≠ 0) :
    returns w e z ↔ ‖z‖ = 1 ∧ ¬ Scalar.Machine.Predicate e := by
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  rw [return_iff w e hz,← zeros w e hp,only_zero w e hp]
  exact and_congr_left' ⟨fun h => by nlinarith [norm_nonneg z],fun h => by simp [h]⟩

theorem local_stability : LS (vector w e) := by
  apply (Radial.stable (A := -profile w e) (smooth w e).neg).mpr
  intro ε hε
  exact ⟨ε/2,by linarith,by linarith,neg_nonpos.mpr (positive _ _ _)⟩

theorem inner {z : ℂ} (hz : ‖z‖ ≤ 1/2) : Basin (vector w e) z :=
  basin w e (by linarith)

/-- Uniform entry into any open disk of radius greater than one,
for initial data in an arbitrary closed disk. -/
theorem uniform_entry (B : ℝ) {r : ℝ} (hr : 1 < r) :
    ∃ T : ℝ, 0 < T ∧ ∀ z : ℂ, ‖z‖ ≤ B → ∀ X, Solves (vector w e) z X → ‖X T‖ < r := by
  let Q := max (r^2) (B^2)
  let q (s : ℝ) := 2 * profile w e s * s
  have hc : Continuous q :=
    (continuous_const.mul (smooth w e (n := 1)).continuous).mul continuous_id
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show r^2 ≤ Q from le_max_left _ _)) hc.continuousOn
  have hs1 : 1 < s := by nlinarith [hs.1]
  have hsp : 0 < s := by linarith
  have hq : 0 < q s := by
    have hp : 0 < profile w e s := lt_of_le_of_ne (positive _ _ _)
      (fun h => hs1.ne ((only_zero w e hsp).mp h.symm).1.symm)
    unfold q
    positivity
  obtain ⟨T,hT⟩ := exists_gt (max 0 (Q / q s))
  rw [max_lt_iff] at hT
  refine ⟨T,hT.1,fun z hz X hX => ?_⟩
  by_contra! h
  have ha := monotone_radius w e hX
  have hzero : ‖X 0‖^2 ≤ Q := by
    rw [hX.1]
    exact le_trans (by nlinarith [norm_nonneg z] : ‖z‖^2 ≤ B^2) (le_max_right _ _)
  have hmem (t : ℝ) (ht : t ∈ Icc 0 T) : ‖X t‖^2 ∈ Icc (r^2) Q := by
    refine ⟨le_trans (by nlinarith : r^2 ≤ ‖X T‖^2)
      (ha ht.1 hT.1.le ht.2), (ha (mem_Ici.mpr le_rfl) ht.1 ht.1).trans hzero⟩
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun u => ‖X u‖^2 + q s * u)
        (-q (‖X t‖^2) + q s) (Icc 0 T) t := by
    convert! ((rate w e hX t ht.1).mono Icc_subset_Ici_self).add
      ((hasDerivAt_id' t).hasDerivWithinAt.const_mul (q s)) using 1
    simp [q]
  have ham := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => by linarith [show q s ≤ q _ from hmin (hmem _ (interior_subset ht))])
  have he := ham (left_mem_Icc.mpr hT.1.le) (right_mem_Icc.mpr hT.1.le) hT.1.le
  linarith [(div_lt_iff₀ hq).mp hT.2,sq_nonneg ‖X T‖]

theorem outer {z : ℂ} {X : ℝ → ℂ} (hX : Solves (vector w e) z X) :
    ∃ t : ℝ, 0 < t ∧ ‖X t‖ < 2 := by
  obtain ⟨T,hT,h⟩ := uniform_entry w e ‖z‖ (by norm_num : (1:ℝ) < 2)
  exact ⟨T,hT,h z le_rfl X hX⟩

open Filter Topology Plane.Radial

/-- With label zero absent, the unit circle is a barrier. Every trajectory
on or outside the circle approaches it, while the open unit disk is the basin. -/
theorem exterior_limit (hn : ¬ Scalar.Machine.Predicate e)
    {z : ℂ} (hz : 1 ≤ ‖z‖) {X : ℝ → ℂ} (hX : Solves (vector w e) z X) :
    Tendsto (fun t => ‖X t‖) atTop (𝓝 1) := by
  have ha : ContDiff ℝ 1 (-profile w e) := (smooth w e).neg
  have h₁ := (only_zero w e zero_lt_one).mpr ⟨rfl,hn⟩
  have hl : 0 ≤ line (-profile w e) 1 := by simp [line,h₁]
  have hu : line (-profile w e) ‖z‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (positive _ _ _)) (norm_nonneg _)
  obtain ⟨γ,hγ⟩ := Scalar.exists_trajectory_of_trap (line_lip ha) hl hu
    (x := ‖z‖) ⟨hz,le_rfl⟩
  obtain ⟨u,hunit,he⟩ := direction z
  have hsame := hX.unique (show Solves (vector w e) z (spin u γ) from he ▸ lift hunit hγ)
    (regular ha).locallyLipschitz
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hsame ht,norm_spin hunit]
    exact hr.trans_le ((hγ.lower (line_lip ha) hl le_rfl (hγ.1.symm ▸ hz) ht).trans
      (le_abs_self _))
  · obtain ⟨T,hT,h⟩ := uniform_entry w e ‖z‖ hr
    filter_upwards [eventually_ge_atTop T] with t ht
    have hsq : ‖X t‖^2 ≤ ‖X T‖^2 := monotone_radius w e hX hT.le (hT.le.trans ht) ht
    nlinarith [h z le_rfl X hX,norm_nonneg (X T)]

theorem basin_iff (hn : ¬ Scalar.Machine.Predicate e) (z : ℂ) :
    Basin (vector w e) z ↔ ‖z‖ < 1 := by
  refine ⟨?_,basin w e⟩
  rintro ⟨X,hX,ht⟩
  by_contra! hz
  exact one_ne_zero (tendsto_nhds_unique (exterior_limit w e hn hz hX)
    (tendsto_zero_iff_norm_tendsto_zero.mp ht))

theorem double (hn : ¬ Scalar.Machine.Predicate e) :
    deriv (fun t : ℝ => profile w e (t^2) * t) 1 = 0 ∧
      0 < deriv (deriv (fun t : ℝ => profile w e (t^2) * t)) 1 :=
  radial_double w e zero_lt_one (by simpa using (only_zero w e zero_lt_one).mpr ⟨rfl,hn⟩)

/-- Promised c.e.-complete family with inner radius one half and outer
radius two. The family uses a single fixed schedule for its Taylor data. -/
theorem outer_entry_program :
    ∃ v : Schedule labels, TaylorData (extension v) ∧
      (∀ i, LS (vector v i)) ∧
      (∀ i z, (vector v i z = 0 ↔ z = 0)) ∧
      (∀ i z, ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => vector v i)) ∧
      (∀ i z, ‖z‖ ≤ 1/2 → Basin (vector v i) z) ∧
      (∀ i z X, Solves (vector v i) z X → ∃ t : ℝ, 0 < t ∧ ‖X t‖ < 2) ∧
      (∀ i z, z ≠ 0 → (returns v i z ↔ ‖z‖ = 1 ∧ ¬ Scalar.Machine.Predicate i)) ∧
      Index.Complete REPred (fun i => GAS (vector v i)) ∧
      ¬ ComputablePred (fun i => GAS (vector v i)) := by
  obtain ⟨v⟩ := schedule labels_enumerable
  exact ⟨v,profile_program v,local_stability v,fun _ _ => Radial.sole _ _,
    complete_circle v,fun i _ => inner v i,fun i _ _ => outer v i,
    fun i _ => unit_circle v i,gas_complete v⟩

end Plane.Interpolation.Outer
