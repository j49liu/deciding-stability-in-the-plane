import Plane.ShearJet

/-!
# Taylor coefficients of vertical derivatives

For small fixed x, sum first over the horizontal index. The resulting
one-variable series recovers each vertical derivative at y = 0. Its
coefficients as a function of x give the mixed derivatives at the origin.
-/
noncomputable section
namespace Plane.Foliate.TaylorShear
open Euler.Net Filter Topology AlgebraicSeries
open Resolve (Expansion Jet GermMap)

variable {A B : Jet} {F H : GermMap} {i : Fin 2} {m : ℕ} {ψ : ℝ → ℝ}

def Solves (H : GermMap) (i : Fin 2) (m : ℕ) (ψ : ℝ → ℝ) :=
  ∀ᶠ x in 𝓝 (0:ℝ), Resolve.along H i (m-1) ψ x = 0

theorem solve (hb : Expansion B H) (hm : 0 < m) (hi : B (0,m) i ≠ 0)
    (hz : iteratedDeriv (m-1) (fun y => H ![0,y] i) 0 = 0) :
    ∃ ψ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ Solves H i m ψ := by
  let g := fun y : ℝ => H ![0,y] i
  have hd : HasDerivAt (iteratedDeriv (m-1) g) ((m.factorial:ℝ) * B (0,m) i) 0 := by
    have hx : AnalyticAt ℝ (iteratedDeriv (m-1) g) 0 := by
      rw [iteratedDeriv_eq_iterate]
      exact (hb.axis_series i).analyticAt.iterated_deriv _
    have he : deriv (iteratedDeriv (m-1) g) 0 = (m.factorial:ℝ) * B (0,m) i := by
      rw [← iteratedDeriv_succ,Nat.sub_add_cancel hm]
      exact hb.axis_deriv i m
    exact he ▸ hx.differentiableAt.hasDerivAt
  obtain ⟨ψ,hψ,h₀,hgraph⟩ := Hit.implicit_root (hb.partial_prod i (m-1)) hz hd
    (mul_ne_zero (by positivity) hi)
  have ht : Tendsto (fun x => (x,ψ x)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds (by simpa [h₀] using hψ.continuousAt.tendsto)
  exact ⟨ψ,hψ,h₀,(ht.eventually hgraph).mono fun _ hx => hx.mpr rfl⟩

def vertical (H : GermMap) (i : Fin 2) (n : ℕ) (z : Pt) : Pt :=
  fun _ => iteratedDeriv n (fun y => H ![z 0,y] i) (z 1)

theorem vertical_analytic (hb : Expansion B H) (i : Fin 2) (n : ℕ) :
    AnalyticAt ℝ (vertical H i n) 0 :=
  analyticAt_pi_iff.mpr fun _ => hb.partial_analytic i n

private theorem vertical_series (hf : Expansion A F) (i : Fin 2) :
    ∀ᶠ x in 𝓝 (0:ℝ), ∀ j, HasSum (fun l : ℕ => x^l * A (l,j) i)
      (iteratedDeriv j (fun y => F ![x,y] i) 0 / (j.factorial:ℝ)) := by
  let p : ℝ × ℝ → Pt := fun a => ![a.1,a.2]
  have ht : Tendsto p (𝓝 (0,0)) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro k
    fin_cases k
    · exact continuous_fst.continuousAt
    exact continuous_snd.continuousAt
  have hm : ∀ᶠ x in 𝓝 (0:ℝ), ∀ᶠ y in 𝓝 (0:ℝ), HasSum (term A ![x,y]) (F ![x,y]) := by
    have h := ht.eventually hf
    rw [nhds_prod_eq] at h
    exact h.curry
  filter_upwards [hm] with x hx
  let u (j : ℕ) := ∑' l : ℕ, x^l * A (l,j) i
  have hu (j : ℕ) : HasSum (fun l : ℕ => x^l * A (l,j) i) (u j) := by
    obtain ⟨y,hy,hy'⟩ := ((hx.filter_mono (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).and
      self_mem_nhdsWithin).exists
    have h := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ((proj i).hasSum hy)).summable.prod_factor j
    have hne : y ≠ 0 := hy'
    apply Summable.hasSum
    apply (h.mul_left ((y^j)⁻¹)).congr
    intro l
    change (y^j)⁻¹ * term A ![x,y] (l,j) i = _
    simp only [term,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.smul_apply,smul_eq_mul]
    field_simp
  have hs : HasFPowerSeriesAt (fun y : ℝ => F ![x,y] i)
      (FormalMultilinearSeries.ofScalars ℝ u) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hx] with y hy
    rw [zero_add]
    apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ((proj i).hasSum hy)).prod_fiberwise
    intro j
    rw [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul]
    apply ((hu j).mul_left (y^j)).congr_fun
    intro l
    change term A ![x,y] (l,j) i = _
    simp only [term,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.smul_apply,smul_eq_mul]
    ring
  intro j
  obtain ⟨r,hr⟩ := hs
  rw [iteratedDeriv_eq_iteratedFDeriv,← hr.factorial_smul 1 j,nsmul_eq_mul]
  simpa [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    mul_div_cancel_left₀ _ (by positivity : (j.factorial:ℝ) ≠ 0)] using hu j

private theorem unique {f g : ℕ → ℝ}
    (h : ∀ᶠ x in 𝓝 (0:ℝ), ∃ a, HasSum (fun i => x^i * f i) a ∧
      HasSum (fun i => x^i * g i) a) (i : ℕ) : f i = g i := by
  let H (x : ℝ) := ∑' i, x^i * f i
  have aux (u : ℕ → ℝ) (hu : ∀ᶠ x in 𝓝 (0:ℝ), HasSum (fun i => x^i * u i) (H x)) :
      HasFPowerSeriesAt H (FormalMultilinearSeries.ofScalars ℝ u) 0 := by
    rw [hasFPowerSeriesAt_iff]
    simpa only [zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul] using hu
  have hf := aux f (h.mono fun _ hx => hx.choose_spec.1.summable.hasSum)
  have hg := aux g (h.mono fun _ hx => by
    unfold H
    rw [hx.choose_spec.1.tsum_eq]
    exact hx.choose_spec.2)
  simpa using congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff i)
    (hf.eq_formalMultilinearSeries hg)

theorem vertical_coeff {n : ℕ} (hb : Expansion B H) (hf : Expansion A (vertical H i n))
    (l j : ℕ) (k : Fin 2) :
    A (l,j) k = ((j+1).ascFactorial n:ℝ) * B (l,j+n) i := by
  apply unique (f := fun b => A (b,j) k)
    (g := fun b => ((j+1).ascFactorial n:ℝ) * B (b,j+n) i) _ l
  filter_upwards [vertical_series hb i,vertical_series hf k] with x hx hy
  refine ⟨_,hy j,?_⟩
  have h' : (fun y => vertical H i n ![x,y] k) =
      iteratedDeriv n (fun y => H ![x,y] i) := rfl
  rw [h',iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  have hh := (hx (j+n)).mul_left ((j+1).ascFactorial n:ℝ)
  have hp : (0:ℝ) < ((j+1).ascFactorial n:ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos j n
  rw [← Nat.factorial_mul_ascFactorial,Nat.cast_mul,mul_div_assoc',
    mul_comm _ (iteratedDeriv _ _ _),mul_div_mul_right _ _ hp.ne'] at hh
  apply hh.congr_fun
  intro b
  ring

end Plane.Foliate.TaylorShear
