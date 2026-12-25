import Plane.Orbit

/-! # Rotating a scalar equation
The angular speed is one. The signed scalar amplitude avoids differentiation
of the norm at zero. Removing the rotation gives an autonomous equation
invariant under reflection in the real axis.
-/
noncomputable section
namespace Plane.Radial
open Plane.ODE Filter Set Topology Complex
open scoped ComplexConjugate

def field (A : ℝ → ℝ) (z : ℂ) := ((A (‖z‖^2) : ℂ) + I) * z
def line (A : ℝ → ℝ) (x : ℝ) := A (x^2) * x
def straight (A : ℝ → ℝ) (z : ℂ) := (A (‖z‖^2) : ℂ) * z

variable {A : ℝ → ℝ} {x : ℝ} {γ : ℝ → ℝ} {X : ℝ → ℂ}

theorem sole (A : ℝ → ℝ) (z : ℂ) : field A z = 0 ↔ z = 0 := by
  have h : (A (‖z‖^2) : ℂ) + I ≠ 0 := by
    intro hv
    simpa using congrArg Complex.im hv
  simp [field,h]

theorem regular {n : WithTop ℕ∞} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (field A) :=
  ((ofRealCLM.contDiff.comp (hA.comp (contDiff_norm_sq ℝ))).add contDiff_const).mul contDiff_id

theorem line_lip (hA : ContDiff ℝ 1 A) : LocallyLipschitz (line A) :=
  ((hA.comp (contDiff_id.pow 2)).mul contDiff_id).locallyLipschitz

def spin (u : ℂ) (γ : ℝ → ℝ) (t : ℝ) := (γ t : ℂ) * exp (t * I) * u
def undo (X : ℝ → ℂ) (t : ℝ) := X t * exp (-t * I)

theorem norm_spin {u : ℂ} (hu : ‖u‖ = 1) (γ : ℝ → ℝ) (t : ℝ) :
    ‖spin u γ t‖ = |γ t| := by
  simp [spin,hu,norm_exp_ofReal_mul_I]

theorem norm_undo (X : ℝ → ℂ) (t : ℝ) : ‖undo X t‖ = ‖X t‖ := by
  simp [undo,← ofReal_neg,norm_exp_ofReal_mul_I]

theorem lift {u : ℂ} (hu : ‖u‖ = 1) (h : Scalar.Trajectory (line A) x γ) :
    Solves (field A) (x * u) (spin u γ) := by
  refine ⟨by simp [spin,h.1],fun t ht => ?_⟩
  have hd := (((hasDerivWithinAt_id t (Ici (0:ℝ))).ofReal_comp).mul_const I).cexp
  have hl := (((h.2 t ht).ofReal_comp).mul hd).mul_const u
  convert! hl using 1
  simp only [field,norm_spin hu,sq_abs,line,ofReal_mul,ofReal_one,id_eq]
  unfold spin
  ring

theorem remove (h : Solves (field A) (x:ℂ) X) : Solves (straight A) (x:ℂ) (undo X) := by
  refine ⟨by simp [undo,h.1],fun t ht => ?_⟩
  have hd := ((((hasDerivWithinAt_id t (Ici (0:ℝ))).ofReal_comp).neg).mul_const I).cexp
  have hl := (h.2 t ht).mul hd
  convert! hl using 1
  simp only [straight,norm_undo,field,ofReal_one,id_eq,Pi.neg_apply]
  unfold undo
  ring

theorem reflect (h : Solves (straight A) (x:ℂ) X) :
    Solves (straight A) (x:ℂ) (fun t => conj (X t)) := by
  refine ⟨by simp [h.1],fun t ht => ?_⟩
  have hd := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)
  change HasDerivWithinAt (fun t => conj (X t)) (conj (straight A (X t))) (Ici 0) t at hd
  simpa [straight] using hd

theorem project (hA : ContDiff ℝ 1 A) (h : Solves (field A) (x:ℂ) X) :
    ∃ γ, Scalar.Trajectory (line A) x γ ∧ ∀ t, 0 ≤ t → |γ t| = ‖X t‖ := by
  have hu := remove h
  have hs : LocallyLipschitz (straight A) :=
    ((ofRealCLM.contDiff.comp (hA.comp (contDiff_norm_sq ℝ))).mul contDiff_id).locallyLipschitz
  have hr (t : ℝ) (ht : 0 ≤ t) : ((undo X t).re : ℂ) = undo X t :=
    conj_eq_iff_re.mp ((reflect hu).unique hu hs ht)
  have hn (t : ℝ) (ht : 0 ≤ t) : |(undo X t).re| = ‖undo X t‖ := by
    simpa only [norm_real,Real.norm_eq_abs] using congrArg norm (hr t ht)
  refine ⟨fun t => (undo X t).re, ⟨by simp [hu.1],fun t ht => ?_⟩,
    fun t ht => (hn t ht).trans (norm_undo X t)⟩
  have hd := reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hu.2 t ht)
  simpa only [Function.comp_def,reCLM_apply,straight,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,← hn t ht,sq_abs,line] using hd

theorem direction (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (‖z‖ : ℂ) * u = z := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa
  refine ⟨z / ‖z‖,?_,mul_div_cancel₀ _ hn⟩
  simp [div_self (norm_ne_zero_iff.mpr hz)]

theorem ls (hA : ContDiff ℝ 1 A) : LS (field A) ↔ Scalar.LS (line A) := by
  constructor
  · intro hl ε he
    obtain ⟨r,hr,h⟩ := hl ε he
    refine ⟨r,hr,fun x hx => ?_⟩
    obtain ⟨⟨X,hX⟩,ht⟩ := h x (by simpa using hx)
    obtain ⟨γ,hγ,_⟩ := project hA hX
    refine ⟨⟨γ,hγ⟩,fun η hη t ht' => ?_⟩
    rw [← norm_spin (norm_one (α := ℂ)) η t]
    exact ht _ (by simpa using lift (norm_one (α := ℂ)) hη) t ht'
  · intro hl ε he
    obtain ⟨r,hr,h⟩ := hl ε he
    refine ⟨r,hr,fun z hz => ?_⟩
    obtain ⟨u,hu,hz'⟩ := direction z
    obtain ⟨⟨γ,hγ⟩,ht⟩ := h ‖z‖ (by simpa using hz)
    have hs : Solves (field A) z (spin u γ) := hz' ▸ lift hu hγ
    refine ⟨⟨_,hs⟩,fun X hX t ht' => ?_⟩
    rw [hX.unique hs (regular hA).locallyLipschitz ht',norm_spin hu]
    exact ht _ hγ t ht'

theorem basin_lift {z : ℂ} (hb : ‖z‖ ∈ Scalar.Basin (line A)) :
    Basin (field A) z := by
  obtain ⟨γ,hγ,ht⟩ := hb
  obtain ⟨u,hu,hz⟩ := direction z
  refine ⟨spin u γ,hz ▸ lift hu hγ,?_⟩
  simpa only [tendsto_zero_iff_norm_tendsto_zero (f := spin u γ),norm_spin hu,Real.norm_eq_abs]
    using tendsto_zero_iff_norm_tendsto_zero.mp ht

theorem basin_project (hA : ContDiff ℝ 1 A) (hb : Basin (field A) (x:ℂ)) :
    x ∈ Scalar.Basin (line A) := by
  obtain ⟨X,hX,ht⟩ := hb
  obtain ⟨γ,hγ,he⟩ := project hA hX
  refine ⟨_,hγ,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  apply (tendsto_zero_iff_norm_tendsto_zero.mp ht).congr'
  exact (eventually_ge_atTop (0:ℝ)).mono fun t h => by simp [he t h]

theorem las (hA : ContDiff ℝ 1 A) : LAS (field A) ↔ Scalar.LAS (line A) := by
  rw [LAS,Scalar.LAS,ls hA]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,fun x hx => basin_project hA (h x (by simpa using hx))⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,fun x hx => basin_lift (h _ (by simpa using hx))⟩

theorem gas (hA : ContDiff ℝ 1 A) : GAS (field A) ↔ Scalar.GAS (line A) := by
  rw [GAS,Scalar.GAS,ls hA]
  exact and_congr_right fun _ => ⟨fun h x => basin_project hA (h x),fun h _ => basin_lift (h _)⟩

end Plane.Radial
