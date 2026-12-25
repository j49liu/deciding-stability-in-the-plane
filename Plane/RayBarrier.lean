import Plane.OscMaximal

/-!
# Axis barriers for the vertical ray argument

The plane is identified with the complex numbers, with real derivative.
We assume a locally Lipschitz vector field tangent to both coordinate
axes and strictly downward in the positive quadrant. A one-sided
differential estimate permits weak signs on the barrier.
-/
namespace Plane.Ray
open Evolution Set Filter Topology Real

private theorem fence {u d : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt u (d t) t) (h₀ : u 0 ≤ 0)
    (hs : ∀ t ∈ Icc 0 T, 0 ≤ u t → d t ≤ K * u t) : u T ≤ 0 := by
  by_contra! h
  let a := u T / exp ((K+1)*T) / 2
  have ha : 0 < a := by unfold a; positivity
  let B (t : ℝ) := a * exp ((K+1)*t)
  have hb (t : ℝ) : 0 < B t := mul_pos ha (exp_pos _)
  have hB (t : ℝ) : HasDerivAt B ((K+1) * B t) t := by
    convert! (((hasDerivAt_id' t).const_mul (K+1)).exp.const_mul a) using 1
    unfold B
    ring
  have he := image_le_of_deriv_right_lt_deriv_boundary (f := u) (a := 0) (b := T)
    (f' := d) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (h₀.trans (hb 0).le) hB (fun t ht h' => by
      have ht' := hs _ (Ico_subset_Icc_self ht) (h'.symm ▸ (hb t).le)
      rw [h'] at ht'
      linarith [hb t]) (right_mem_Icc.mpr hT)
  have h' : B T = u T / 2 := by unfold B a; field_simp
  linarith

private theorem positive {u d : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt u (d t) t) (h₀ : 0 < u 0)
    (hs : ∀ t ∈ Icc 0 T, |d t| ≤ K * |u t|) : 0 < u T := by
  let B (t : ℝ) := u 0 * exp (-K*t)
  have hb (t : ℝ) : 0 < B t := mul_pos h₀ (exp_pos _)
  have hB (t : ℝ) : HasDerivAt B (-K * B t) t := by
    convert! (((hasDerivAt_id' t).const_mul (-K)).exp.const_mul (u 0)) using 1
    unfold B
    ring
  have hle : B T - u T ≤ 0 := by
    apply fence (K := K) (d := fun t => -K * B t - d t) hT
      (fun t ht => (hB t).sub (hd t ht)) (by simp [B])
    intro t ht hp
    have h : |u t| ≤ 2 * B t - u t := abs_le.mpr (by
      change 0 ≤ B t - u t at hp
      constructor <;> linarith [hb t])
    rw [Pi.sub_apply]
    linarith [mul_le_mul_of_nonneg_left h hK,(abs_le.mp (hs _ ht)).1]
  linarith [hb T]

structure Data (F : ℂ → ℂ) : Prop where
  lip : LocallyLipschitz F
  vertical : ∀ z : ℂ, z.re = 0 → (F z).re = 0
  horizontal : ∀ z : ℂ, z.im = 0 → (F z).im = 0
  down : ∀ z : ℂ, 0 ≤ z.re → 0 < z.im → (F z).im < 0

variable {F : ℂ → ℂ} {f : Evolution ℂ} {z : ℂ} {T : ℝ}

theorem Data.zero (h : Data F) : F 0 = 0 :=
  Complex.ext (h.vertical 0 rfl) (h.horizontal 0 rfl)

theorem dx (hf : f.Solves F) (hl : f.live z T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => (f.run z s).re) (F (f.run z t)).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf z t ht.1 (live_mono hl ht))

theorem dy (hf : f.Solves F) (hl : f.live z T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => (f.run z s).im) (F (f.run z t)).im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf z t ht.1 (live_mono hl ht))

namespace Data
variable (h : Data F) (hf : f.Solves F)
include h

private theorem compare (hl : f.live z T) (P : ℂ → ℂ) (hp : Continuous P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) T,
      ‖F (f.run z t) - F (P (f.run z t))‖ ≤ K * dist (f.run z t) (P (f.run z t)) := by
  have hc := (isCompact_Icc.image_of_continuousOn (continuous_run hl))
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hc.union (hc.image hp)) h.lip.locallyLipschitzOn
  refine ⟨K,K.coe_nonneg,fun t ht => ?_⟩
  rw [← dist_eq_norm]
  exact hK.dist_le_mul _ (.inl ⟨_,ht,rfl⟩) _ (.inr ⟨_,⟨_,ht,rfl⟩,rfl⟩)

private theorem x_bound (hl : f.live z T) (a : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) T,
      |(F (f.run z t)).re - (F ⟨a,(f.run z t).im⟩).re| ≤ K * |(f.run z t).re - a| := by
  have hc : Continuous (fun w : ℂ => (⟨a,w.im⟩:ℂ)) := by
    have he : (fun w : ℂ => (⟨a,w.im⟩:ℂ)) = fun w => (a:ℂ) + w.im * Complex.I := by
      funext w; apply Complex.ext <;> simp
    rw [he]; fun_prop
  obtain ⟨K,hK,hb⟩ := h.compare hl _ hc
  refine ⟨K,hK,fun t ht => ?_⟩
  have he : dist (f.run z t) (⟨a,(f.run z t).im⟩:ℂ) = |(f.run z t).re - a| := by
    rw [← Complex.eta (f.run z t),Complex.dist_mk]
    simp [Real.sqrt_sq_eq_abs]
  rw [← he]
  exact (Complex.abs_re_le_norm _).trans (hb t ht)

include hf

theorem x_pos (hl : f.live z T) (hx : 0 < z.re) (hT : 0 ≤ T) :
    0 < (f.run z T).re := by
  obtain ⟨K,hK,hb⟩ := h.x_bound hl 0
  apply positive (u := fun t => (f.run z t).re) (d := fun t => (F (f.run z t)).re)
    hT hK (fun _ ht => dx hf hl ht) (by simpa [f.start])
  intro t ht
  simpa [h.vertical _ (show (⟨0,(f.run z t).im⟩:ℂ).re = 0 from rfl)] using hb t ht

theorem y_pos (hl : f.live z T) (hy : 0 < z.im) (hT : 0 ≤ T) :
    0 < (f.run z T).im := by
  have hc : Continuous (fun w : ℂ => (w.re:ℂ)) := by fun_prop
  obtain ⟨K,hK,hb⟩ := h.compare hl _ hc
  apply positive (u := fun t => (f.run z t).im) (d := fun t => (F (f.run z t)).im)
    hT hK (fun _ ht => dy hf hl ht) (by simpa [f.start])
  intro t ht
  have he : dist (f.run z t) ((f.run z t).re:ℂ) = |(f.run z t).im| := by
    rw [dist_eq_norm,show f.run z t - ((f.run z t).re:ℂ) = ((f.run z t).im:ℂ)*Complex.I by
      linear_combination -(Complex.re_add_im (f.run z t))]
    simp
  have hi := (Complex.abs_im_le_norm _).trans (hb t ht)
  simpa [he,h.horizontal _ (Complex.ofReal_im _)] using hi

theorem descending (hl : f.live z T) (hx : 0 < z.re) (hy : 0 < z.im) :
    StrictAntiOn (fun t => (f.run z t).im) (Icc (0:ℝ) T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (Complex.continuous_im.comp_continuousOn (continuous_run hl))
  intro t ht
  have hu := interior_subset ht
  rw [Function.comp_def,(dy hf hl hu).deriv]
  exact h.down _ (h.x_pos hf (live_mono hl hu) hx hu.1).le
    (h.y_pos hf (live_mono hl hu) hy hu.1)

theorem x_upper (hl : f.live z T) (hT : 0 ≤ T) {a : ℝ} (h₀ : z.re ≤ a)
    (hs : ∀ t ∈ Icc 0 T, (F ⟨a,(f.run z t).im⟩).re ≤ 0) : (f.run z T).re ≤ a := by
  obtain ⟨K,_,hb⟩ := h.x_bound hl a
  apply sub_nonpos.mp
  apply fence (u := fun s => (f.run z s).re - a) (d := fun s => (F (f.run z s)).re)
    (K := K) hT (fun t ht => (dx hf hl ht).sub_const a) (by simpa [f.start])
  intro t ht hp
  have hh := hb t ht
  rw [abs_of_nonneg hp] at hh
  linarith [(abs_le.mp hh).2,hs _ ht]

theorem x_lower (hl : f.live z T) (hT : 0 ≤ T) {a : ℝ} (h₀ : a ≤ z.re)
    (hs : ∀ t ∈ Icc 0 T, 0 ≤ (F ⟨a,(f.run z t).im⟩).re) : a ≤ (f.run z T).re := by
  obtain ⟨K,_,hb⟩ := h.x_bound hl a
  apply sub_nonpos.mp
  apply fence (u := fun s => a - (f.run z s).re) (d := fun s => -(F (f.run z s)).re)
    (K := K) hT (fun t ht => (dx hf hl ht).const_sub a) (by simpa [f.start])
  intro t ht hp
  have hh := hb t ht
  rw [abs_sub_comm (f.run z t).re,abs_of_nonneg hp] at hh
  linarith [(abs_le.mp hh).1,hs _ ht]

end Data
end Plane.Ray
