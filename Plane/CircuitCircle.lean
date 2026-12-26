import Plane.CircuitJoin

/-! # The circle of directions cut at a single ray -/
noncomputable section
namespace Plane.Foliate.Circuit
open Set Filter Topology BlowupJet
variable {α : Type*} {C : Labels α} {L : ℂ → ℝ} {i j : Bool} {c : ℝ} {k : α}

def hor (C : Labels α) (L : ℂ → ℝ) (i : Bool) (u : ℝ) :=
  C.tag (fun x => L ⟨sign i*x,sign i*x*u⟩)

theorem hor_shift (C : Labels α) (L : ℂ → ℝ) (i : Bool) (c t : ℝ) :
    X C (pull L false c) i t = hor C L i (t+c) := rfl

theorem hor_around (h : Across C (pull L false c) false i false) :
    ∃ k, Around (hor C L i) c k := by
  obtain ⟨l,hh,_⟩ := h
  refine ⟨l,?_⟩
  have ht : Tendsto (fun x => x-c) (𝓝[≠] c) (𝓝[≠] 0) := by
    simpa using pos_shift one_ne_zero (c := c)
  filter_upwards [ht.eventually hh] with x hx
  simpa only [hor_shift,sub_add_cancel] using hx (by simp)

theorem hor_swap (C : Labels α) (L : ℂ → ℝ) (i j : Bool)
    {t : ℝ} (ht : 0 < sign j * t) :
    X C (pull L true 0) (xor i j) t⁻¹ = hor C L i t := by
  refine Eq.trans (C.scale (fun y => pull L true 0 ⟨sign (xor i j)*y,t⁻¹⟩) ht).symm ?_
  apply congrArg C.tag
  funext x
  apply congrArg L
  have he : sign (xor i j) * (sign j*t*x) = sign i*x*t := by
    cases i <;> cases j <;> norm_num [sign] <;> ring
  change Complex.mk (sign (xor i j) * (sign j*t*x) * (t⁻¹ + 0))
    (sign (xor i j) * (sign j*t*x)) = _
  rw [he,add_zero,mul_inv_cancel_right₀ (right_ne_zero_of_mul ht.ne')]

theorem hor_far (c : ℝ) (h : Slab C (pull L true 0) false (xor i j) false k) :
    ∀ᶠ t in atTop, hor C L i (sign j*t+c) = k := by
  let a := fun t => t + sign j*c
  have ht : Tendsto a atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have he : ∀ t, sign j * (sign j*t+c) = a t := by
    intro t
    cases j <;> simp [sign,a]
    ring
  have hu : Tendsto (fun t => (sign j*t+c)⁻¹) atTop (𝓝[≠] (0:ℝ)) := by
    have hv := (pos_scale (sign_ne j)).comp (tendsto_inv_atTop_nhdsGT_zero.comp ht)
    apply hv.congr'
    filter_upwards with t
    change sign j * (a t)⁻¹ = _
    rw [← he,mul_inv,← mul_assoc,mul_inv_cancel₀ (sign_ne _),one_mul]
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hu.eventually h.1] with t hv hw
  rw [← he] at hv
  rw [← hor_swap C L i j hv]
  exact hw (by simp)

theorem hor_glue (h : ∀ d, d ≠ c → ∃ k, Around (hor C L i) d k)
    (hv : Slab C (pull L true 0) false (xor i j) false k)
    {l : α} (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), X C (pull L false c) i (sign j*t) = l) :
    l = k := by
  refine glue ?_ hl (hor_far c hv)
  intro t ht
  obtain ⟨q,hq⟩ := h (sign j*t+c)
    (by simpa using mul_ne_zero (sign_ne j) ht.ne')
  refine ⟨q,?_⟩
  have hu : Tendsto (fun x => sign j*x+c) (𝓝[≠] t) (𝓝[≠] (sign j*t+c)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Continuous (fun x : ℝ => sign j*x+c) by fun_prop).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun he => hx (mul_left_cancel₀ (sign_ne _) (add_right_cancel he))
  exact hu.eventually hq

/-- Follow the two ends of the slit via the vertical charts and the
opposite open semicircle. -/
theorem close (h : ∀ i d, (i = false → d ≠ c) → Across C (pull L false d) false i false)
    (v : ∀ i, Across C (pull L true 0) false i false)
    (p : Bool → α)
    (hp : ∀ j, ∀ᶠ t in 𝓝[>] (0:ℝ), X C (pull L false c) false (sign j*t) = p j) :
    p false = p true := by
  choose k hk using v
  have hd (i : Bool) (d : ℝ) (hu : d ≠ c) := hor_around (h i d (fun _ => hu))
  obtain ⟨l,hl,_⟩ := h true c (by simp)
  have hq (j : Bool) : l = k (xor true j) :=
    hor_glue (hd true) (hk (xor true j))
      (((pos_scale (sign_ne j)).eventually hl).mono fun _ hh => hh (by simp))
  have hr (j : Bool) : p j = k (xor false j) :=
    hor_glue (hd false) (hk (xor false j)) (hp j)
  exact (hr false).trans ((hq true).symm.trans ((hq false).trans (hr true).symm))

end Plane.Foliate.Circuit
