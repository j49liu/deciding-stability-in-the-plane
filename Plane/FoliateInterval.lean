import Plane.FoliateMove

/-! # The incoming test between consecutive exceptional roots -/
noncomputable section
namespace Plane.Foliate.Grid
open Euler.Net AlgebraicSeries BlowupJet Axis Filter Topology Set
open Resolve (Jet Expansion)
open Focal.Exact (algebraicNames)

variable {L : Labels} {x y : ℝ}

theorem Same.symm (h : Same L x y) : Same L y x := fun a ha =>
  ⟨(h a ha).1.symm,(h a ha).2.symm⟩

theorem Same.outside (h : Same L x y) (hn : x ≠ y) : x ∉ cuts L := by
  intro ht
  have := h x ht
  exact hn (le_antisymm (not_lt.mp fun hlt => lt_irrefl x (this.1.mpr hlt))
    (not_lt.mp fun hlt => lt_irrefl x (this.2.mpr hlt)))

theorem Same.nz (h : Same L x y) (hn : x ≠ y) : x ≠ 0 :=
  fun he => h.outside hn (by rw [he];exact mem_insert ..)

theorem Same.mul_pos (h : Same L x y) (r : ℝ) : 0 < r*x ↔ 0 < r*y := by
  have hs := h 0 (mem_insert ..)
  simp only [mul_pos_iff,hs.1,hs.2]

theorem Same.between (h : Same L x y) (hn : x < y) {z : ℝ} (hz : z ∈ Icc x y) :
    z ∉ cuts L := by
  intro ha
  by_cases he : x = z
  · exact h.outside hn.ne (he.symm ▸ ha)
  exact hz.2.not_gt ((h _ ha).1.mp (lt_of_le_of_ne hz.1 he))

theorem Same.compare {f : ℝ → ℝ} (h : Same L x y) (hf : Continuous f)
    (hz : ∀ a, f a = 0 → a ∈ cuts L) : f x < 0 ↔ f y < 0 := by
  have hs {x y : ℝ} (he : Same L x y) (hl : f x < 0) : f y < 0 := by
    by_contra! hu
    rcases lt_trichotomy x y with ht | rfl | ht
    · obtain ⟨z,hh,hz'⟩ := intermediate_value_Icc ht.le hf.continuousOn
        (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hl.le,hu⟩)
      exact he.between ht hh (hz z hz')
    · exact hu.not_gt hl
    obtain ⟨z,hh,hz'⟩ := intermediate_value_Icc' ht.le hf.continuousOn
      (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hl.le,hu⟩)
    exact he.symm.between ht hh (hz z hz')
  exact ⟨hs h,hs h.symm⟩

theorem Same.allowed (h : Same L x y) (b i j u : Bool) :
    compatible b i j false x u ↔ compatible b i j false y u := by
  by_cases he : x = y
  · rw [he]
  simp [compatible,h.nz he,h.symm.nz (Ne.symm he),h.mul_pos]

variable {A : Jet} {e m : ℕ} {inv : Bool} {F : Pt → Pt}

theorem regular (h : Cover false e m inv L) (he : Coefficients machine e A)
    (hx : x ∉ cuts L) :
    Terminal (child A false x m) false ∧ child A false x m (0,0) ≠ 0 := by
  have hn : ¬ ∃ r ∈ L, x = algebraicNames.val r.1 := by
    rintro ⟨r,hr,hu⟩
    exact hx (.inr ⟨r,hr,hu.symm⟩)
  refine ⟨of_not_not fun ht => hn (candidates h he ht),?_⟩
  intro hz
  have hz' : numerator false x A (m,0) = 0 := by simpa [child,divide] using hz
  have hs := (h.spec he).2.2.2 x
  obtain ⟨r,hr,hx,_⟩ := hs.mp (by simp [hz'])
  exact hn ⟨r,hr,hx⟩

theorem Same.normal (hs : Same L x y) (h : Cover false e m inv L)
    (he : Coefficients machine e A) {r : ℝ} (hr : r ≠ 0) (i : Bool) :
    sign i * (r * numerator false x A (m,0) 0) < 0 ↔
    sign i * (r * numerator false y A (m,0) 0) < 0 := by
  obtain ⟨_,_,hi,hf⟩ := h.spec he
  cases inv
  · apply hs.compare (f := fun t => sign i * (r * numerator false t A (m,0) 0))
    · have hp : (fun t => numerator false t A (m,0) 0) =
          fun t => (exceptional false 0 A m 0).eval t := by
        funext t
        simp [exceptional_eval]
      exact continuous_const.mul (continuous_const.mul
        (show Continuous (fun t => numerator false t A (m,0) 0) by
          rw [hp];exact Polynomial.continuous _))
    · intro t ht
      have hz := (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (sign_ne i))).resolve_left hr
      obtain ⟨u,hu,hx,_⟩ := (hf t).mp hz
      exact .inr ⟨u,hu,hx.symm⟩
  · simp [hi.mp rfl]

theorem Same.incoming {n : ℝ → ℕ} {G : ℝ → Pt → Pt}
    (hs : Same L x y) (h : Cover false e m inv L) (he : Coefficients machine e A)
    (hf : Alone F) (hg : ∀ c, Step A F false c (n c) (G c))
    {r : ℝ} (hr : r ≠ 0) (u j : Bool) {corner : ℝ → Bool}
    (hb : ∀ c, c ≠ 0 → corner c = false) :
    Incoming (G x) (r * orientation false u (n x)) (region (corner x) u j) ↔
    Incoming (G y) (r * orientation false u (n y)) (region (corner y) u j) := by
  by_cases hxy : x = y
  · rw [hxy]
  have hl (c : ℝ) : n c = m := (hg c).leading.unique ((h.spec he).1 c)
  have hr' : r * orientation false u m ≠ 0 :=
    mul_ne_zero hr (mul_ne_zero (sign_ne _) (pow_ne_zero _ (sign_ne _)))
  have hv (c : ℝ) (hc : c ∉ cuts L) :
      Incoming (G c) (r * orientation false u (n c)) (region (corner c) u j) ↔
      sign u * (r * orientation false u m * numerator false c A (m,0) 0) < 0 := by
    obtain ⟨ht,hz⟩ := regular h he hc
    have hy := (hg c).expansion
    rw [hl] at hy
    rw [hb c (fun e => hc (by rw [e];exact mem_insert ..)),hl,
      incoming_terminal hy ((hg c).alone hf) hr' ht,Test,ite_eq_right hz]
    simp [child,divide]
  rw [hv x (hs.outside hxy),hv y (hs.symm.outside (Ne.symm hxy))]
  exact hs.normal h he hr' u

end Plane.Foliate.Grid
