import Plane.FoliateLiftNormalize

/-! # Analytic normal factors at an invariant axis -/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries Resolve Filter Topology BlowupLift
open BlowupJet (sign first)
open Escape (coords)

variable {A : Jet} {F : Pt → Pt} {r : ℝ} {i j : Bool}

private def perm (s : Bool) (w : Pt) : Pt := if s then ![w 1,w 0] else w
private def indices (s : Bool) : Index ≃ Index := if s then Equiv.prodComm _ _ else Equiv.refl _
private def B (s : Bool) (A : Jet) (p : Index) : Pt := fun _ => A (indices s p) (first s)
private def H (s : Bool) (F : Pt → Pt) (w : Pt) : Pt := fun _ => F (perm s w) (first s)

private theorem perm_twice (s : Bool) (w : Pt) : perm s (perm s w) = w := by
  funext k
  cases s <;> fin_cases k <;> rfl

private theorem perm_zero (s : Bool) : perm s 0 = 0 := by
  funext k
  cases s <;> fin_cases k <;> rfl

private theorem perm_analytic (s : Bool) : AnalyticAt ℝ (perm s) 0 := by
  cases s
  · exact analyticAt_id
  have he : perm true = coords ∘ orient true ∘ coords.symm := by
    funext z k
    fin_cases k <;> rfl
  rw [he]
  exact (coords.analyticAt _).comp ((analytic_orient _ _).comp (coords.symm.analyticAt _))

private theorem perm_near (s : Bool) : Tendsto (perm s) (𝓝 0) (𝓝 0) := by
  simpa only [perm_zero] using (perm_analytic s).continuousAt.tendsto

private theorem sliced (s : Bool) (hf : Expansion A F) : Expansion (B s A) (H s F) := by
  filter_upwards [(perm_near s).eventually hf] with w hw
  have hv := (proj (first s)).hasSum ((indices s).hasSum_iff.mpr hw)
  apply tendsto_pi_nhds.mpr
  intro k
  have hs : HasSum (fun p => term (B s A) w p k) (H s F w k) := by
    apply hv.congr_fun
    intro p
    cases s
    · rfl
    simp [proj,B,indices,term,perm,mul_comm]
  simpa only [HasSum,Finset.sum_apply] using! hs

theorem Inv.factor {s : Bool} (hi : Inv A s) (hf : Expansion A F) :
    ∃ p : Pt → ℝ, AnalyticAt ℝ p 0 ∧ p 0 = A (idx (!s) 1) (first s) ∧
      ∀ᶠ w in 𝓝 0, F w (first s) = w (first s) * p w := by
  have hd : BlowupJet.Divisible 1 (B s A) := by
    intro n k hn
    obtain rfl : n = 0 := by omega
    funext l
    cases s <;> exact hi k
  obtain ⟨G,hg,he⟩ := BlowupJet.divide_near (sliced s hf) hd
  have ht : Expansion (BlowupJet.divide 1 (B s A)) G := hg
  refine ⟨fun w => G (perm s w) 0,?_,?_,?_⟩
  · exact ((proj 0).analyticAt _).comp (ht.analytic.comp_of_eq (perm_analytic s) (perm_zero _))
  · dsimp only
    rw [perm_zero,ht.center]
    cases s <;> rfl
  filter_upwards [(perm_near s).eventually he] with w hw
  have hu := congrFun hw 0
  simp only [H,perm_twice,pow_one,Pi.smul_apply,smul_eq_mul] at hu
  cases s <;> exact hu

private theorem moved (i j : Bool) : Tendsto (coords ∘ mirror i j) (𝓝 0) (𝓝 0) := by
  simpa using ((coords.analyticAt _).comp (mirror_analytic i j 0)).continuousAt.tendsto

private theorem rescaled {p : Pt → ℝ} (hp : AnalyticAt ℝ p 0) (r : ℝ) (i j : Bool) :
    AnalyticAt ℝ (fun z => -r * p (coords (mirror i j z))) 0 :=
  analyticAt_const.mul (hp.comp_of_eq ((coords.analyticAt _).comp (mirror_analytic _ _ _))
    (by simp))

theorem backward_re_apply (F : Pt → Pt) (r : ℝ) (i j : Bool) (w : ℂ) :
    (backward F r i j w).re = -(sign i * (r * F (coords (mirror i j w)) 0)) := by
  simp [backward,conjugate,mirror,complexify]

theorem backward_im_apply (F : Pt → Pt) (r : ℝ) (i j : Bool) (w : ℂ) :
    (backward F r i j w).im = -(sign j * (r * F (coords (mirror i j w)) 1)) := by
  simp [backward,conjugate,mirror,complexify]

theorem backward_re (hf : Expansion A F) (hi : Inv A false) (r : ℝ) (i j : Bool) :
    ∃ p : ℂ → ℝ, AnalyticAt ℝ p 0 ∧ p 0 = -r * A (1,0) 0 ∧
      ∀ᶠ w in 𝓝 0, (backward F r i j w).re = w.re * p w := by
  obtain ⟨p,hp,h0,he⟩ := hi.factor hf
  refine ⟨_,rescaled hp r i j,by simpa [idx,first] using congrArg (fun x => -r * x) h0,?_⟩
  filter_upwards [(moved i j).eventually he] with w hw
  change F (coords (mirror i j w)) 0 = sign i * w.re * p (coords (mirror i j w)) at hw
  rw [backward_re_apply,hw]
  cases i <;> simp [sign] <;> ring

theorem backward_im (hf : Expansion A F) (hi : Inv A true) (r : ℝ) (i j : Bool) :
    ∃ q : ℂ → ℝ, AnalyticAt ℝ q 0 ∧ q 0 = -r * A (0,1) 1 ∧
      ∀ᶠ w in 𝓝 0, (backward F r i j w).im = w.im * q w := by
  obtain ⟨p,hp,h0,he⟩ := hi.factor hf
  refine ⟨_,rescaled hp r i j,by simpa [idx,first] using congrArg (fun x => -r * x) h0,?_⟩
  filter_upwards [(moved i j).eventually he] with w hw
  change F (coords (mirror i j w)) 1 = sign j * w.im * p (coords (mirror i j w)) at hw
  rw [backward_im_apply,hw]
  cases j <;> simp [sign] <;> ring

theorem backward_vertical (hf : Expansion A F) (r : ℝ) (i j : Bool) :
    fderiv ℝ (fun w => (backward F r i j w).im) 0 Complex.I = -r * A (0,1) 1 := by
  let g (w : ℂ) := (backward F r i j w).im
  let v (y : ℝ) := Complex.mk 0 y
  let q (y : ℝ) := F ![0,y] 1
  have ha : AnalyticAt ℝ g (v 0) :=
    (Complex.imCLM.analyticAt _).comp (backward_analytic hf r i j)
  have hv : HasDerivAt v Complex.I 0 :=
    deriv_pair (hasDerivAt_const _ _) (hasDerivAt_id' _)
  have hq : HasDerivAt q (A (0,1) 1) 0 := by
    have hd := (hf.axis_series 1).analyticAt.differentiableAt.hasDerivAt
    have he : deriv q 0 = A (0,1) 1 := by
      simpa [q] using hf.axis_deriv 1 1
    exact he ▸ (show HasDerivAt q (deriv q 0) 0 from hd)
  have he : g ∘ v = fun y => -(sign j * (r * q (sign j * y))) := by
    funext y
    have hv : coords (mirror i j (v y)) = ![0,sign j * y] := by
      funext k
      fin_cases k <;> simp [mirror,v]
    simp only [Function.comp_apply,g,backward_im_apply,hv,q]
  have hu := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hv
  rw [he] at hu
  have hx := (hasDerivAt_id' (0:ℝ)).const_mul (sign j)
  have hy : HasDerivAt q (A (0,1) 1) (sign j * 0) := by simpa using hq
  have ht := (((hy.comp 0 hx).const_mul r).const_mul (sign j)).neg
  exact (hu.unique ht).trans (by cases j <;> simp [sign])

end Plane.Foliate
