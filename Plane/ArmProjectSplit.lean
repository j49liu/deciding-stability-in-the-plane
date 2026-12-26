import Plane.ArmProjectFamily

/-! # Projection across one blow-up -/

noncomputable section
namespace Plane.Resolve.Arm
open Euler.Net AlgebraicSeries BlowupJet Filter Topology Set

variable {A : Jet} {F : GermMap} {m : ℕ} {a : Option Bool}

def centers (A : Jet) (m : ℕ) : Set (Bool × ℝ) :=
  {p | (p.1 = true → p.2 = 0) ∧ child A m p.1 p.2 (0,0) = 0}

theorem finite_centers (ho : Order A m) : (centers A m).Finite := by
  have h := finite_univ.biUnion fun s (_ : s ∈ (univ : Set Bool)) =>
    (ho.finite s).image (Prod.mk s)
  exact h.subset fun p hp => mem_iUnion₂.mpr ⟨p.1,mem_univ _,p.2,hp.2,rfl⟩

private def project (i : centers A m) (γ : ℝ → Pt) : ℝ → Pt :=
  chart i.val.1 i.val.2 ∘ γ

private theorem separate {G : centers A m → GermMap} {C : centers A m → Set (ℝ → Pt)}
    (hC : ∀ i, Family (some (incident a i.val.1 i.val.2)) (G i) (C i))
    {i j : centers A m} {γ η : ℝ → Pt} (hγ : γ ∈ C i) (hη : η ∈ C j) :
    ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), p.1 ≠ 0 → project i γ p.1 = project j η p.2 →
      project i γ = project j η ∧ p.1 = p.2 := by
  have hg := (hC i).branch _ hγ
  have hh := (hC j).branch _ hη
  have hx : Tendsto Prod.fst (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) := continuousAt_fst
  have hy : Tendsto Prod.snd (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) := continuousAt_snd
  have hu := (hg.near.comp hx).prodMk_nhds (hh.near.comp hy)
  have he := hu.eventually (chart_separation i.property.1 j.property.1)
  by_cases hij : i = j
  · subst j
    filter_upwards [he,hx.eventually hg.inside,(hC i).separate γ hγ η hη]
      with p hp hi hne hn heq
    obtain ⟨rfl,hp'⟩ := hne hn (hp (hi hn).1.1 heq).2
    exact ⟨rfl,hp'⟩
  filter_upwards [he,hx.eventually hg.inside] with p hp hi hn heq
  exact (hij (Subtype.ext (hp (hi hn).1.1 heq).1)).elim

/-- The only children that contribute arcs lie over zeros of the leading
homogeneous terms. Compactness of directions supplies the common domain
on which the projected family covers all remaining zeros. -/
theorem split (ho : Order A m)
    (h : ∀ s c, (s = true → c = 0) → ∃ G : GermMap,
      Expansion (child A m s c) G ∧
      (∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) ∧
      ∃ C, Family (some (incident a s c)) G C) :
    ∃ C, Family a F C := by
  have := (finite_centers ho).to_subtype
  choose G hg ht C hC using fun i : centers A m => h i.val.1 i.val.2 i.property.1
  let D := ⋃ i, project i '' C i
  refine ⟨D,finite_iUnion (fun i => (hC i).finite.image _),?_,?_,?_⟩
  · intro γ hγ
    obtain ⟨i,η,hη,rfl⟩ := mem_iUnion.mp hγ
    exact ((hC i).branch _ hη).project i.property.1 (ht i)
  · intro γ hγ η hη
    obtain ⟨i,γ,hg,rfl⟩ := mem_iUnion.mp hγ
    obtain ⟨j,η,hh,rfl⟩ := mem_iUnion.mp hη
    exact separate hC hg hh
  intro ε hε
  suffices ∀ᶠ z in 𝓝 (0:Pt), z ≠ 0 → Off a z → F z = 0 →
      ∃ γ ∈ D, ∃ t : ℝ, t ≠ 0 ∧ |t| < ε ∧ γ t = z by
    filter_upwards [this] with z hz hoff
    apply hz _ hoff
    cases a with
    | none => exact hoff
    | some _ => exact fun h0 => hoff.1 (congrFun h0 0)
  apply eventually_charts.mpr
  intro s c hc
  by_cases hz : child A m s c (0,0) = 0
  · let i : centers A m := ⟨(s,c),hc,hz⟩
    filter_upwards [ht i,off_chart a hc,(hC i).covers ε hε] with z hw hu hv hx hoff he
    have h0 : G i z = 0 := by
      by_contra hn
      exact smul_ne_zero (pow_ne_zero m hx) hn (hw.symm.trans he)
    obtain ⟨γ,hγ,t,hn,hε',rfl⟩ := hv (hu.mp hoff) h0
    exact ⟨project i γ,mem_iUnion.mpr ⟨i,γ,hγ,rfl⟩,t,hn,hε',rfl⟩
  obtain ⟨H,hH,hf,_⟩ := h s c hc
  have hn : H 0 ≠ 0 := by rw [hH.center]; exact hz
  filter_upwards [hf,hH.analytic.continuousAt.eventually_ne hn] with z hw hu hx _ he
  exact (smul_ne_zero (pow_ne_zero m hx) hu (hw.symm.trans he)).elim

end Plane.Resolve.Arm
