import Plane.GerkoOrbitCurve
import Plane.GerkoPolynomial

/-!
# Periodic orbits in real and complex coordinates

The correspondence uses the original, unscaled polynomial field.
No hypothesis on equilibria is needed. A nonconstant periodic
solution is disjoint from the stationary set by local uniqueness.
-/

open Set Plane.LocalFlow
open Hilbert16.ODE

namespace Plane.Evolution.PolynomialChart

variable (d : ℕ) (C : ℕ → ℕ → ℂ)

local notation "L" => Complex.equivRealProdCLM
local notation "P" => componentPoly d (fun j i => Complex.re (C j i))
local notation "Q" => componentPoly d (fun j i => Complex.im (C j i))

private theorem coordinates (z : ℂ) :
    L (raw d C z) = (MvPolynomial.eval ![(L z).1,(L z).2] P,
      MvPolynomial.eval ![(L z).1,(L z).2] Q) :=
  Prod.ext (component_eval d C z).1 (component_eval d C z).2

theorem gerko_orbit {x : ℂ} (hx : (original d C).Returns x) (hn : raw d C x ≠ 0) :
    Orbit P Q (L '' (original d C).Cycle x) := by
  have hr : Reverses (original d C) (negative d C) :=
    reverses (raw_regular d C) (raw_zero d C)
  have hs : (original d C).Solves (raw d C) :=
    evolution_solves (raw_regular d C) (raw_zero d C)
  obtain ⟨γ,hγ,⟨T,hT,hp⟩,⟨a,b,hab⟩,he⟩ := hx.periodic_curve hr hs hn
  refine ⟨L ∘ γ,?_,⟨T,hT,fun t => congrArg L (hp t)⟩,
    ⟨a,b,fun he' => hab ((L).injective he')⟩,by rw [range_comp,he]⟩
  intro t
  simp only [Function.comp_apply,← coordinates]
  exact (L).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hγ t)

theorem gerko_original {S : Set (ℝ × ℝ)} (h : Orbit P Q S) :
    ∃ x ∈ (original d C).Cycles, raw d C x ≠ 0 ∧ S = L '' (original d C).Cycle x := by
  obtain ⟨γ,hγ,⟨T,hT,hp⟩,⟨a,b,hab⟩,rfl⟩ := h
  let δ := (L).symm ∘ γ
  have hr (t : ℝ) : L (δ t) = γ t := (L).apply_symm_apply _
  have hd (t : ℝ) : HasDerivAt δ (raw d C (δ t)) t := by
    have he := coordinates d C (δ t)
    rw [hr] at he
    have ha := hγ t
    rw [← he] at ha
    have hb := (L).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ha
    change HasDerivAt δ ((L).symm (L (raw d C (δ t)))) t at hb
    rwa [(L).symm_apply_apply] at hb
  let x := δ 0
  have hδ : Function.Periodic δ T := fun t => congrArg (L).symm (hp t)
  have ha (t : ℝ) : Arc (raw d C) x t δ := ⟨rfl,fun u _ => hd u⟩
  have he (t : ℝ) : (original d C).run x t = δ t :=
    (ha t).value (raw_regular d C).locallyLipschitz
  have hn : raw d C x ≠ 0 := by
    intro hz
    have eq (t : ℝ) : γ t = L x := by
      have hc : Arc (raw d C) x t (fun _ => x) :=
        ⟨rfl,fun u _ => by rw [hz];exact hasDerivAt_const u _⟩
      have he' : δ t = x := (ha t).unique hc (raw_regular d C).locallyLipschitz right_mem_uIcc
      rw [← hr t,he']
    exact hab ((eq a).trans (eq b).symm)
  have hret : (original d C).Returns x := by
    refine ⟨T,hT,⟨δ,ha T⟩,?_⟩
    rw [he]
    simpa only [zero_add] using hδ 0
  refine ⟨x,⟨fun e => hn (e.symm ▸ raw_zero d C),hret⟩,hn,?_⟩
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (-t/T)
    have ht : 0 ≤ t+n*T := by linarith [(div_lt_iff₀ hT).mp hn]
    exact ⟨δ t,⟨t+n*T,ht,(he _).trans (hδ.nat_mul n t)⟩,hr t⟩
  · rintro ⟨_,⟨t,_,rfl⟩,rfl⟩
    exact ⟨t,by rw [he,hr]⟩

end Plane.Evolution.PolynomialChart
