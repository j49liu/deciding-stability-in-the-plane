import Plane.ChooseRayAxis
import Plane.ProbeCoords
import Plane.Isolates
import Plane.FocalExact

/-! # A leading-coefficient certificate for transversality

The normal component on the positive real axis has only the (k,0)
coefficient in degree k. The other input is a remainder bound for
degree k on an explicitly given neighborhood of zero.
-/

noncomputable section
namespace Plane.ChooseRay
open Plane.Isolates Euler.Net Set Filter Topology Finset
open Escape (coords)

def rad (n : ℕ) := 1/((n:ℝ)+1)

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

theorem rad_anti : Antitone rad :=
  fun i j hij => one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hij) _)

abbrev Tails := ℕ → ℕ → ℕ → ℕ → Prop

def Tails.Enumerable (q : Tails) :=
  REPred (fun y : ℕ × ℕ × ℕ × ℕ => q y.1 y.2.1 y.2.2.1 y.2.2.2)

structure Tails.Bounds (q : Tails) (e : ℕ) (F : Pt → Pt) (p : Isolates.Series) : Prop where
  total : ∀ k, ∃ d C, q e k d C
  bound : ∀ k d C, q e k d C → ∀ z : Pt, ‖z‖ ≤ rad d →
    ‖F z - p.partialSum (k+1) z‖ ≤ (C:ℝ) * ‖z‖^(k+1)

def orient (s : Bool) (x : ℝ) := if s then x else -x

def Pass (v : Read) (g : Graph) (q : Tails) (e n : ℕ) (s : Bool) :=
  ∃ k a d C, q e k d C ∧ d ≤ n ∧ g e k 0 a ∧
    (∀ i < k, ∃ b, g e i 0 b ∧ v b.2 = 0) ∧
    (C:ℝ) < ((n:ℝ)+1)*orient s (v a.2)

variable {F : ℂ → ℂ} {p : Isolates.Series} {v : Read} {g : Graph} {q : Tails}
  {e n k : ℕ} {s : Bool}

private theorem axis (h : Program v g e (pointField F) p)
    {a : Coeff} (ha : g e k 0 a) (r : ℝ) :
    p k (fun _ => coords (r:ℂ)) 1 = r^k * v a.2 := by
  choose c hc using h.total
  let u (i : ℕ) := if i = k then a else c i (k-i)
  have hu (i : ℕ) (_ : i < k+1) : g e i (k-i) (u i) := by
    unfold u
    split
    · subst i; simpa using ha
    · exact hc _ _
  rw [h.exact k u hu,homogeneous,sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k))]
  · simp [u]
  · intro i hi hne
    have hlt : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hi)) hne
    simp [zero_pow (Nat.sub_pos_of_lt hlt).ne']

private theorem normal_term (h : Program v g e (pointField F) p)
    (hz : ¬ ∀ᶠ r : ℝ in 𝓝 0, (F r).im = 0) :
    ∃ k a, g e k 0 a ∧ v a.2 ≠ 0 := by
  by_contra! hzero
  apply hz
  have ht : Tendsto (fun r : ℝ => coords (r:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      (coords.continuous.comp Complex.continuous_ofReal).continuousAt.tendsto (x := 0)
  filter_upwards [ht.eventually h.expansion.eventually_hasSum] with r hr
  have hs := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasSum hr
  have he (i : ℕ) : (p i (fun _ => coords (r:ℂ))) 1 = 0 := by
    obtain ⟨a,ha⟩ := h.total i 0
    rw [axis h ha,hzero i a ha,mul_zero]
  change HasSum (fun i => (p i (fun _ => coords (r:ℂ))) 1)
    (pointField F (0 + coords (r:ℂ)) 1) at hs
  simp only [he,zero_add,pointField,coords.symm_apply_apply,coord_im] at hs
  exact hs.unique hasSum_zero

private theorem jet (h : Program v g e (pointField F) p) {a : Coeff} (ha : g e k 0 a)
    (hz : ∀ i < k, ∃ b, g e i 0 b ∧ v b.2 = 0) (r : ℝ) :
    p.partialSum (k+1) (coords (r:ℂ)) 1 = r^k * v a.2 := by
  rw [FormalMultilinearSeries.partialSum,Finset.sum_apply,
    sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k))]
  · exact axis h ha r
  · intro i hi hne
    obtain ⟨b,hb,hb'⟩ := hz i (lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hi)) hne)
    rw [axis h hb,hb',mul_zero]

theorem Pass.sound (h : Program v g e (pointField F) p)
    (ht : Tails.Bounds q e (pointField F) p) (hp : Pass v g q e n s) :
    ∀ r ∈ Ioc 0 (rad n), 0 < orient s (Cycle.speed F 1 (Slit.pt 1 r)) := by
  obtain ⟨k,a,d,C,hq,hd,ha,hz,hC⟩ := hp
  intro r hr
  have he : ‖coords (r:ℂ)‖ = r := by
    simp [norm_point,abs_of_pos hr.1,max_eq_left hr.1.le]
  have hu := ht.bound _ _ _ hq _ (he.trans_le (hr.2.trans (rad_anti hd)))
  rw [he] at hu
  have hu' := (norm_le_pi_norm _ (1 : Fin 2)).trans hu
  rw [Pi.sub_apply,pointField,coords.symm_apply_apply,coord_im,jet h ha hz,Real.norm_eq_abs] at hu'
  have hc : (C:ℝ)*r < orient s (v a.2) := by
    apply (mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg C)).trans_lt
    rw [rad,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),mul_comm]
    exact hC
  have hw := mul_lt_mul_of_pos_left hc (pow_pos hr.1 k)
  obtain ⟨hm,hM⟩ := abs_le.mp hu'
  cases s <;> simp [orient,Cycle.speed,Slit.pt] at hw ⊢ <;> rw [pow_succ] at hm hM <;> nlinarith

theorem pass_complete (h : Program v g e (pointField F) p)
    (ht : Tails.Bounds q e (pointField F) p) (hz : ¬ ∀ᶠ r : ℝ in 𝓝 0, (F r).im = 0) :
    ∃ s, ∀ᶠ n in atTop, Pass v g q e n s := by
  classical
  have hne := normal_term h hz
  let k := Nat.find hne
  obtain ⟨a,ha,ha'⟩ := Nat.find_spec hne
  have hh : ∀ i < k, ∃ b, g e i 0 b ∧ v b.2 = 0 := by
    intro i hi
    obtain ⟨b,hb⟩ := h.total i 0
    exact ⟨b,hb,of_not_not (fun hn => Nat.find_min hne hi ⟨b,hb,hn⟩)⟩
  obtain ⟨s,hs⟩ : ∃ s, 0 < orient s (v a.2) := by
    rcases lt_or_gt_of_ne ha' with ht|ht
    · exact ⟨false,neg_pos.mpr ht⟩
    · exact ⟨true,ht⟩
  obtain ⟨d,C,hq⟩ := ht.total k
  obtain ⟨N,hN⟩ := exists_nat_gt ((C:ℝ)/orient s (v a.2))
  refine ⟨s,?_⟩
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop N] with n hd hn
  exact ⟨k,a,d,C,hq,hd,ha,hh,(div_lt_iff₀ hs).mp
    (hN.trans ((Nat.cast_le.mpr hn).trans_lt (lt_add_one _)))⟩

end Plane.ChooseRay
