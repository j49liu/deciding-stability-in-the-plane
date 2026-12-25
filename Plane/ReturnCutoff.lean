import Plane.ReturnLabels
import Plane.Score

/-!
# The angular cutoff in the smooth example

The independent variable is the angle, starting on the positive x-axis.
We work with the actual polar equation on one turn. Existence, uniqueness
and the section data are explicit input hypotheses. Constancy of the
radius and detection of omitted labels are conclusions.
-/

noncomputable section
namespace Plane.Return.Cutoff
open Filter Set Topology Real

def d (t : ℝ) : ℝ := exp (-exp t)
def χ (x : ℝ) : ℝ := if 0 < x then d (1 / x) else 0

def q (H : ℝ → ℝ → ℝ) (t T : ℝ) : ℝ :=
  if sin t = 0 then 0 else d ((cos t / sin t)^2) * χ (1 - H (cos t / sin t) T)

def b (H : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  let T := 1/r^2
  d T * (sin T ^ 2 + q H t T)

def radius (n : ℕ) : ℝ := √(1 / (π * (n + 1 : ℝ)))

theorem d_pos (t : ℝ) : 0 < d t := exp_pos _

theorem q_nonneg (H : ℝ → ℝ → ℝ) (t T : ℝ) : 0 ≤ q H t T := by
  unfold q χ
  split
  · exact le_rfl
  · apply mul_nonneg (d_pos _).le
    split
    · exact (d_pos _).le
    · exact le_rfl

theorem b_nonneg (H : ℝ → ℝ → ℝ) (t r : ℝ) : 0 ≤ b H t r :=
  mul_nonneg (d_pos _).le (add_nonneg (sq_nonneg _) (q_nonneg _ _ _))

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_zero : Tendsto radius atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := π⁻¹)).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  unfold radius
  simpa [one_div,mul_comm] using h.sqrt

theorem radius_eq {r : ℝ} (hr : 0 < r) (n : ℕ) :
    radius n = r ↔ 1/r^2 = π * (n + 1 : ℝ) := by
  rw [radius,Real.sqrt_eq_iff_eq_sq (by positivity) hr.le, one_div, one_div]
  constructor <;> intro h <;> rw [← h,inv_inv]

variable {U : ℕ → ℕ → Prop} {H : ℕ → ℝ → ℝ → ℝ} {e : ℕ} {r : ℝ}

theorem vanishing_iff (hs : BandScore U H) (hr : 0 < r) :
    (∀ t ∈ Ioo 0 (2*π), b (H e) t r = 0) ↔
      ∃ n, ¬ U e (n+1) ∧ radius n = r := by
  constructor
  · intro hz
    have h0 := hz π ⟨pi_pos, by linarith [pi_pos]⟩
    obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp (show sin (1/r^2) = 0 by
      simpa [b,q,sin_pi,(d_pos _).ne'] using h0)
    have hkp : (0 : ℝ) < k := pos_of_mul_pos_left
      (by rw [hk]; positivity : 0 < (k : ℝ) * π) pi_pos.le
    have hk' : (0 : ℤ) < k := by exact_mod_cast hkp
    obtain ⟨n,hn⟩ : ∃ n : ℕ, k = (↑(n+1) : ℤ) := ⟨k.toNat-1,by omega⟩
    subst k
    push_cast at hk
    have hT : 1/r^2 = π * (n + 1 : ℝ) := hk.symm.trans (mul_comm _ _)
    refine ⟨n,fun hu => ?_,(radius_eq hr _).mpr hT⟩
    obtain ⟨η,hη,h⟩ := hs.accepted e _ hu
    obtain ⟨R,_,hR,hH⟩ := h 0
    have hH' := (hH (1/r^2) (by rw [abs_of_pos (by positivity : 0 < 1/r^2),
      hT,Nat.cast_add,Nat.cast_one,sub_self,abs_zero]; exact hη)).1
    let t := π/2 - arctan R
    have ht : t ∈ Ioo 0 (2*π) :=
      ⟨sub_pos.mpr (arctan_lt_pi_div_two _),by dsimp [t]; linarith [arctan_pos.mpr hR,pi_pos]⟩
    have hsin : sin t ≠ 0 := by
      rw [show t = _ from rfl,sin_pi_div_two_sub]
      exact (cos_arctan_pos _).ne'
    have hcot : cos t / sin t = R := by
      simp only [t,cos_pi_div_two_sub,sin_pi_div_two_sub,← tan_eq_sin_div_cos,tan_arctan]
    have hqp : 0 < q (H e) t (1/r^2) := by
      rw [q,ite_eq_right hsin,hcot,χ,ite_eq_left (show 0 < 1 - H e R (1/r^2) by linarith)]
      exact mul_pos (d_pos _) (d_pos _)
    exact (mul_pos (d_pos (1/r^2)) (add_pos_of_nonneg_of_pos (sq_nonneg _) hqp)).ne'
      (hz t ht)
  · rintro ⟨n,hm,he⟩ t _
    have hT := (radius_eq hr _).mp he
    have hsin : sin (1/r^2) = 0 := by
      rw [hT,mul_comm]
      simpa using sin_nat_mul_pi (n+1)
    have hH := hs.missing e _ hm (cos t / sin t) (1/r^2)
      (by rw [abs_of_pos (by positivity : 0 < 1/r^2),hT,Nat.cast_add,Nat.cast_one,sub_self,abs_zero]
          norm_num)
    simp only [b,q,χ,hsin,not_lt.mpr (sub_nonpos.mpr hH.le),↓reduceIte,mul_zero,ite_self]
    ring


def Arc (σ : ℝ) (B : ℝ → ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = r ∧ ContinuousOn u (Icc 0 (2*π)) ∧
  ∀ t ∈ Ioo 0 (2*π), 0 < u t ∧ HasDerivAt u (σ * (u t * B t (u t))) t

/-- The radial equation along one turn, including existence and uniqueness
of the endpoint for positive solutions. -/
structure Turn (σ : ℝ) (B : ℝ → ℝ → ℝ) (a : ℝ) (P : ℝ → ℝ) : Prop where
  exists_arc : ∀ r ∈ Ioo 0 a, ∃ u, Arc σ B r u
  ends : ∀ r ∈ Ioo 0 a, ∀ u, Arc σ B r u → u (2*π) = P r

variable {a σ : ℝ} {P : ℝ → ℝ} {u : ℝ → ℝ}

theorem Arc.mono (h : Arc σ (b (H e)) r u) :
    (0 ≤ σ → MonotoneOn u (Icc 0 (2*π))) ∧ (σ ≤ 0 → AntitoneOn u (Icc 0 (2*π))) := by
  have he : interior (Icc 0 (2*π)) = Ioo 0 (2*π) := interior_Icc
  have hd : DifferentiableOn ℝ u (interior (Icc 0 (2*π))) := by
    rw [he]
    exact fun t ht => (h.2.2 t ht).2.differentiableAt.differentiableWithinAt
  constructor
  · intro hσ
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.2.1 hd ?_
    rw [he]
    intro t ht
    obtain ⟨hp,h'⟩ := h.2.2 t ht
    rw [h'.deriv]
    exact mul_nonneg hσ (mul_nonneg hp.le (b_nonneg _ _ _))
  · intro hσ
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) h.2.1 hd ?_
    rw [he]
    intro t ht
    obtain ⟨hp,h'⟩ := h.2.2 t ht
    rw [h'.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg hσ (mul_nonneg hp.le (b_nonneg _ _ _))

theorem Turn.direction (h : Turn σ (b (H e)) a P) (hr : r ∈ Ioo 0 a) :
    (0 ≤ σ → r ≤ P r) ∧ (σ ≤ 0 → P r ≤ r) := by
  obtain ⟨u,hu⟩ := h.exists_arc _ hr
  have hp : 0 ≤ 2*π := by positivity
  have ht := h.ends _ hr u hu
  have hl := left_mem_Icc.mpr hp
  have hr' := right_mem_Icc.mpr hp
  constructor
  · intro hσ
    simpa only [hu.1,ht] using hu.mono.1 hσ hl hr' hp
  · intro hσ
    simpa only [hu.1,ht] using hu.mono.2 hσ hl hr' hp

theorem Turn.fixed (h : Turn σ (b (H e)) a P) (hs : BandScore U H) (hσ : σ ≠ 0)
    (hr : r ∈ Ioo 0 a) : P r = r ↔ ∃ n, ¬U e (n+1) ∧ radius n = r := by
  rw [← vanishing_iff hs hr.1]
  constructor
  · intro hp t ht
    obtain ⟨u,hu⟩ := h.exists_arc _ hr
    have h0 : 0 ≤ 2*π := by positivity
    have he := (h.ends _ hr u hu).trans hp
    have hconst : ∀ y ∈ Icc 0 (2*π), u y = r := by
      intro y hy
      rcases le_total 0 σ with hσ'|hσ'
      · exact le_antisymm
          ((hu.mono.1 hσ' hy (right_mem_Icc.mpr h0) hy.2).trans_eq he)
          (hu.1.symm.trans_le (hu.mono.1 hσ' (left_mem_Icc.mpr h0) hy hy.1))
      · exact le_antisymm
          ((hu.mono.2 hσ' (left_mem_Icc.mpr h0) hy hy.1).trans_eq hu.1)
          (he.symm.trans_le (hu.mono.2 hσ' hy (right_mem_Icc.mpr h0) hy.2))
    have hder : HasDerivAt u 0 t := (hasDerivAt_const t r).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using hconst y (Ioo_subset_Icc_self hy))
    have hz := (hu.2.2 t ht).2.unique hder
    simpa only [hconst t (Ioo_subset_Icc_self ht),mul_eq_zero,hσ,hr.1.ne',false_or] using hz
  · intro hz
    symm
    apply h.ends _ hr (fun _ => r)
    refine ⟨rfl,continuousOn_const,fun t ht => ⟨hr.1,?_⟩⟩
    simpa only [hz t ht,mul_zero] using hasDerivAt_const t r

theorem classification (hs : BandScore U H) (g : Germ P a) (h : Turn σ (b (H e)) a P) :
    (0 < σ → (LS P ↔ Set.Infinite {n | ¬ U e (n+1)}) ∧ ¬ LAS P) ∧
    (σ < 0 → LS P ∧ (LAS P ↔ Set.Finite {n | ¬ U e (n+1)})) := by
  constructor
  · intro hσ
    exact g.labelled_outward radius_pos radius_zero
      ⟨a,g.radius,fun _ hr => h.fixed hs hσ.ne' hr⟩
      ⟨a,g.radius,fun _ hr => (h.direction hr).1 hσ.le⟩
  · intro hσ
    exact g.labelled_inward radius_pos radius_zero
      ⟨a,g.radius,fun _ hr => h.fixed hs hσ.ne hr⟩
      ⟨a,g.radius,fun _ hr => (h.direction hr).2 hσ.le⟩

end Plane.Return.Cutoff
