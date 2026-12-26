import Plane.AlgebraicSeriesLocalOracle

/-!
# Local Taylor programs yield uniform global representatives

A successful finite search selects the clipping radius. Inside the open
Euclidean disk of that radius the original field and its representative
agree. The representative has a uniform point and compact bound oracle.
-/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler.Net Focal.Exact ChooseRay
open Escape (coords)

def extend (F : ℂ → ℂ) (d : ℕ) : ℂ → ℂ :=
  coords.symm ∘ (pointField F ∘ clip d) ∘ coords

theorem point_extend (F : ℂ → ℂ) (d : ℕ) :
    pointField (extend F d) = pointField F ∘ clip d := by
  funext z
  simp [extend,pointField]

theorem extend_eq {F : ℂ → ℂ} {d : ℕ} {z : ℂ} (hz : ‖z‖ ≤ rad (halfIndex d)) :
    extend F d z = F z := by
  simp [extend,clip_eq ((norm_coords z).trans hz)]

variable {g : Isolates.Graph} {u : Disk} {D : ℕ → Prop} {F : ℕ → ℂ → ℂ}

theorem local_bridge (hg : Isolates.Enumerable g) (hu : Disk.Enumerable u)
    (h : ∀ e, D e → ∃ A, Germ g u e A (pointField (F e))) :
    ∃ (X : ℕ → ℂ → ℂ) (k : ℕ → ℕ) (R : ℕ × ℕ → Prop) (q : Tails) (_ : Probe.Data D X),
      REPred R ∧ Tails.Enumerable q ∧
      ∀ e, D e → (∀ j, R (e,j) ↔ j = k e) ∧
        (∀ z, ‖z‖ < rad (k e) → X e z = F e z ∧ AnalyticAt ℝ (X e) z) ∧
        ∃ p, Isolates.Program algebraicNames.val g e (pointField (X e)) p ∧
          Tails.Bounds q e (pointField (X e)) p := by
  obtain ⟨V,d,C,hv,hs⟩ := select hg hu (G := fun e => pointField (F e)) h
  let X e := extend (F e) (d e)
  have ho (e : ℕ) (he : D e) : Accurate (oracle hg hv) e (pointField (X e)) := by
    obtain ⟨A,hA⟩ := hs e he
    rw [show X e = extend (F e) (d e) by rfl,point_extend]
    exact hA.accurate hg hv
  have hl (e : ℕ) (he : D e) : LocallyLipschitz (X e) := by
    have hp : LocallyLipschitz (pointField (X e)) := by
      apply Series.local_lipschitz
      intro R
      obtain ⟨M,hM⟩ := (ho e he).get R
      exact ⟨M,(ho e he).bounds R M hM⟩
    simpa [Function.comp_def] using coords.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
      (hp.comp coords.toContinuousLinearMap.lipschitzWith.locallyLipschitz)
  have hz (e : ℕ) (he : D e) : X e 0 = 0 := by
    obtain ⟨A,hA⟩ := hs e he
    have hz' : pointField (X e) 0 = 0 := by
      unfold X
      rw [point_extend]
      exact hA.program.zero
    apply coords.injective
    simpa [pointField] using hz'
  let s : Probe.Data D X := ⟨hl,hz,_,ho⟩
  refine ⟨X,fun e => halfIndex (d e),radii V,estimates V,s,radii_re hv,estimates_re hv,?_⟩
  intro e he
  obtain ⟨A,hA⟩ := hs e he
  refine ⟨hA.radius,fun z hz => ⟨extend_eq hz.le,?_⟩,?_⟩
  · have ha := hA.majorant.analytic hA.represents ((norm_coords z).trans_lt hz)
    exact (coords.symm.analyticAt _).comp (ha.comp (coords.analyticAt _))
  · unfold X
    rw [point_extend]
    exact ⟨series A,hA.program,hA.bounds⟩


section Stability
open Set Plane.ODE

variable {X Y : ℂ → ℂ} {x : ℂ} {r : ℝ} {γ : ℝ → ℂ}

private theorem replace (he : ∀ z, ‖z‖ < r → X z = Y z)
    (hγ : Solves X x γ) (hb : ∀ t, 0 ≤ t → ‖γ t‖ < r) : Solves Y x γ := by
  refine ⟨hγ.1,fun t ht => ?_⟩
  change HasDerivWithinAt γ (Y (γ t)) (Ici 0) t
  rw [← he _ (hb t ht)]
  exact hγ.2 t ht

private theorem agree (hX : LocallyLipschitz X) (he : ∀ z, ‖z‖ < r → X z = Y z)
    (hγ : Solves X x γ) (hb : ∀ t, 0 ≤ t → ‖γ t‖ < r) (η : ℝ → ℂ) :
    Solves X x η ↔ Solves Y x η := by
  constructor
  · intro hη
    exact replace he hη (fun t ht => (congrArg norm (hη.unique hγ hX ht)).trans_lt (hb t ht))
  intro hη
  apply replace (fun z hz => (he z hz).symm) hη
  intro t ht
  by_contra! hbad
  have hc : ContinuousOn η (Icc 0 t) := hη.2.continuousOn.mono Icc_subset_Ici_self
  let B := Icc (0:ℝ) t ∩ (fun s => ‖η s‖) ⁻¹' Ici r
  have hB : IsCompact B := isCompact_Icc.of_isClosed_subset
    (hc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s,hs,hs'⟩ := hB.exists_isLeast ⟨t,right_mem_Icc.mpr ht,hbad⟩
  have hprev (u : ℝ) (hu : u ∈ Ico 0 s) : ‖η u‖ < r := by
    by_contra! hn
    exact (not_le.mpr hu.2) (hs' ⟨⟨hu.1,hu.2.le.trans hs.1.2⟩,hn⟩)
  have h₁ : ContinuousOn γ (Icc 0 s) := hγ.2.continuousOn.mono Icc_subset_Ici_self
  have h₂ : ContinuousOn η (Icc 0 s) := hη.2.continuousOn.mono Icc_subset_Ici_self
  let U := γ '' Icc 0 s ∪ η '' Icc 0 s
  have hU : IsCompact U := (isCompact_Icc.image_of_continuousOn h₁).union
    (isCompact_Icc.image_of_continuousOn h₂)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hU
    hX.locallyLipschitzOn
  have hu := ODE_solution_unique_of_mem_Icc_right (v := fun _ => X)
    (s := fun _ => U) (K := L) (fun _ _ => hL)
    h₁ (fun u hu => (hγ.2 u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun u hu => Or.inl ⟨u,Ico_subset_Icc_self hu,rfl⟩)
    h₂ (fun u hu => by
      rw [he _ (hprev u hu)]
      exact (hη.2 u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun u hu => Or.inr ⟨u,Ico_subset_Icc_self hu,rfl⟩) (hγ.1.trans hη.1.symm)
  have hh := hb s hs.1.1
  rw [hu (right_mem_Icc.mpr hs.1.1)] at hh
  exact (not_le.mpr hh) hs.2

private theorem transfer (hs : LS X)
    (ha : ∃ δ > (0:ℝ), ∀ x, ‖x‖ < δ → ∀ γ, Solves X x γ ↔ Solves Y x γ) :
    LS Y ∧ (LAS X → LAS Y) := by
  obtain ⟨δ,hδ,ha⟩ := ha
  have hy : LS Y := by
    intro ε hε
    obtain ⟨d,hd,h⟩ := hs ε hε
    refine ⟨min δ d,lt_min hδ hd,fun x hx => ?_⟩
    simp only [← ha x (lt_min_iff.mp hx).1]
    exact h x (lt_min_iff.mp hx).2
  refine ⟨hy,?_⟩
  rintro ⟨_,d,hd,h⟩
  refine ⟨hy,min δ d,lt_min hδ hd,fun x hx => ?_⟩
  obtain ⟨γ,hγ,ht⟩ := h x (lt_min_iff.mp hx).2
  exact ⟨γ,(ha x (lt_min_iff.mp hx).1 γ).mp hγ,ht⟩

/-- The representative can replace the original germ in both local
stability questions. No regularity away from the germ is needed for Y. -/
theorem stability (hX : LocallyLipschitz X) (hr : 0 < r)
    (he : ∀ z, ‖z‖ < r → X z = Y z) :
    (LS X ↔ LS Y) ∧ (LAS X ↔ LAS Y) := by
  have forward (h : LS X) : LS Y ∧ (LAS X → LAS Y) := by
    obtain ⟨d,hd,hs⟩ := h r hr
    refine transfer h ⟨d,hd,fun x hx => ?_⟩
    obtain ⟨⟨γ,hγ⟩,hb⟩ := hs x hx
    exact agree hX he hγ (hb γ hγ)
  have backward (h : LS Y) : LS X ∧ (LAS Y → LAS X) := by
    obtain ⟨d,hd,hs⟩ := h r hr
    refine transfer h ⟨d,hd,fun x hx => ?_⟩
    obtain ⟨⟨γ,hγ⟩,hb⟩ := hs x hx
    have hγ' := replace (fun z hz => (he z hz).symm) hγ (hb γ hγ)
    exact fun η => (agree hX he hγ' (hb γ hγ) η).symm
  exact ⟨⟨fun h => (forward h).1,fun h => (backward h).1⟩,
    ⟨fun h => (forward h.1).2 h,fun h => (backward h.1).2 h⟩⟩

end Stability
end Plane.AlgebraicSeries
