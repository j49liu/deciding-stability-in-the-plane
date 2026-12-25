import Plane.Gate

/-! # Local holomorphic bounds for the angular term -/
noncomputable section
namespace Plane.Gate
open Tame Pole Patch Metric

def A (g : Space → ℂ) (w : Space) := (1 - g w)⁻¹
def B (g : Space → ℂ) (w : Space) := cut (reciprocal w) * cut (angle w ^ 2) * cut (A g w)
def term (H : Formula) (z : ℂ) :=
  Plane.Return.Cutoff.d (T z) * Cutoff.Q H z

variable {H : Formula} {g : Space → ℂ} {r : ℝ}
  (hg : Represents (fun x => H (slope x) (T x)) g) (hr : 2 ≤ r)

abbrev GoodAt (H : Formula) (r : ℝ) (f : Space → ℂ) :=
  Good (window (active H) r) (size H r) embed f

include hr
theorem bound (x : ℂ) (hx : x ∈ window (active H) r) :
    2 ≤ size H r x := (limits hr hx.1).1

theorem coordinates (i : Fin 2) : GoodAt H r (fun w => w i) := by
  apply good_coord (bound hr)
  refine ⟨1,fun x hx => ?_⟩
  rw [pow_one]
  exact (component_bound _ _).trans (hx.2.trans (limits hr hx.1).2.1)

theorem variable_R : GoodAt H r R :=
  Good.add (bound hr) (coordinates hr 0)
    (Good.mul (bound hr) (coordinates hr 1) (good_const (bound hr) Complex.I))

theorem coordinate_T : GoodAt H r reciprocal := by
  have h := bound (H := H) hr
  have hs : GoodAt H r square := Good.add h (Good.mul h (coordinates hr 0) (coordinates hr 0))
    (Good.mul h (coordinates hr 1) (coordinates hr 1))
  refine Good.inv h hs ⟨1,fun x hx => ?_⟩
  have hn : x ≠ 0 := fun he => hx.1.1 (he ▸ rfl)
  have hp := norm_pos_iff.mpr hn
  rw [sq_real,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_one]
  rw [inv_le_comm₀ (by linarith [h _ hx]) (by positivity)]
  simpa [T] using (limits hr hx.1).2.2.1

theorem coordinate_q : GoodAt H r angle := by
  have h := bound (H := H) hr
  refine Good.mul h (coordinates hr 0) (Good.inv h (coordinates hr 1) ⟨1,fun x hx => ?_⟩)
  change _ ≤ ‖(x.im : ℂ)‖
  rw [Complex.norm_real,Real.norm_eq_abs,pow_one]
  rw [inv_le_comm₀ (by linarith [h _ hx]) (abs_pos.mpr hx.1.1)]
  exact (limits hr hx.1).2.2.2.2


include hg
omit hr in
theorem real_A (x : ℂ) : A g (embed x) = (((gap H x)⁻¹:ℝ) : ℂ) := by
  simp [A,hg.1,gap]

theorem coordinate_A : GoodAt H r (A g) := by
  have h := bound (H := H) hr
  have h' := hg.2 _ _ h (coordinate_q hr) (coordinate_T hr)
  refine Good.inv h (Good.sub h (good_const h 1) h') ⟨1,fun x hx => ?_⟩
  rw [hg.1,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    pow_one]
  change _ ≤ |gap H x|
  rw [abs_of_pos hx.1.2,inv_le_comm₀ (by linarith [h _ hx]) hx.1.2]
  exact (limits hr hx.1).2.2.2.1

omit hr in
theorem agrees (x : ℂ) (hx : x ∈ active H) :
    (term H x : ℂ) = B g (embed x) := by
  have h : 0 < 1 - H (x.re/x.im) (1/‖x‖^2) := hx.2
  simp only [B,real_A hg,real_T,real_angle,term,Cutoff.Q,ite_eq_right hx.1,
    Plane.Return.Cutoff.χ,ite_eq_left h,Plane.Return.Cutoff.d,cut,gap,slope,T]
  push_cast
  simp only [one_div]
  ring

omit hg hr in
theorem inactive (x : ℂ) (hx : x ∉ active H) : term H x = 0 := by
  by_cases hy : x.im = 0
  · simp [term,Cutoff.Q,hy]
  have ha : ¬ 0 < 1-H (x.re/x.im) (1/‖x‖^2) := fun h => hx ⟨hy,h⟩
  simp only [term,Cutoff.Q,ite_eq_right hy,Plane.Return.Cutoff.χ,ite_eq_right ha,mul_zero]


variable (hs : ∀ u v, 0 ≤ H u v)
include hs

theorem shield {k : ℕ} (hk : 1 ≤ k)
    (ha : DiskBound (window (active H) r) (size H r) (A g) k)
    (x : ℂ) (hx : x ∈ window (active H) r) :
    ball x ((size H r x ^ k)⁻¹) ⊆ active H := by
  intro y hy
  have ht : embed y ∈ ball (embed x) ((size H r x ^ k)⁻¹) := by
    rw [mem_ball,dist_eq_norm,← map_sub]
    rw [mem_ball,dist_eq_norm] at hy
    exact lt_of_le_of_lt ((embed.le_opNorm _).trans (mul_le_of_le_one_left
      (norm_nonneg _) norm_embed)) hy
  have hh := (ha _ hx _ ht).2.1
  rw [real_A hg,real_A hg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  refine ⟨?_,inv_pos.mp (by linarith [(abs_le.mp hh).1,gap_large hs hx.1])⟩
  intro he
  have hl := (limits hr hx.1).2.2.2.2
  have h1 : 1 ≤ size H r x := by linarith [bound hr _ hx]
  have hi := inv_anti₀ (inv_pos.mpr (abs_pos.mpr hx.1.1)) (hl.trans (le_self_pow₀ h1 (by omega : k ≠ 0)))
  rw [inv_inv] at hi
  rw [mem_ball,dist_comm,dist_eq_norm] at hy
  have hm := Complex.abs_im_le_norm (x-y)
  rw [Complex.sub_im,he,sub_zero] at hm
  exact hy.not_ge (hi.trans hm)


theorem estimate {p : Space → ℂ} (hp : GoodAt H r p) :
    Nonempty (Estimate (active H) (fun w => B g w * p w) r) := by
  have hu := bound (H := H) hr
  obtain ⟨i,hi⟩ := disk hu (coordinate_T hr)
  obtain ⟨j,hj⟩ := disk hu (Good.pow hu (coordinate_q hr) 2)
  obtain ⟨l,hl⟩ := disk hu (coordinate_A hg hr)
  obtain ⟨m,hm⟩ := disk hu hp
  let k := 1+i+j+l+m
  have ha := hl k (by unfold k; omega)
  have hp' : 0 < r := by linarith
  refine ⟨⟨size H r,k,k,1/(8*r),by positivity,hu,
    shield hg hr hs (by unfold k; omega) ha,?_⟩⟩
  intro x hx w hw
  obtain ⟨ht,ht',_⟩ := hi k (by unfold k; omega) _ hx _ hw
  obtain ⟨hq,hq',_⟩ := hj k (by unfold k; omega) _ hx _ hw
  obtain ⟨hb,hb',_⟩ := ha _ hx _ hw
  obtain ⟨hf,_,hf'⟩ := hm k (by unfold k; omega) _ hx _ hw
  rw [real_T] at ht'
  simp only [real_angle,← Complex.ofReal_pow] at hq'
  rw [real_A hg] at hb'
  refine ⟨(((ht.cexp.neg.cexp).mul (hq.cexp.neg.cexp)).mul (hb.cexp.neg.cexp)).mul hf,?_⟩
  rw [norm_mul,mul_comm]
  have h0 : 0 < size H r x := by linarith [hu x hx]
  exact mul_le_mul hf' (product_control hr (u := size H r x) (a := T x) (b := slope x ^ 2) rfl (gap_large hs hx.1) ht' hq' hb')
    (norm_nonneg _) (by positivity)

end Plane.Gate
