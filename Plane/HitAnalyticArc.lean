import Plane.HitAnalyticShort

/-! # Extending analyticity along a single compact trajectory -/

noncomputable section
namespace Plane.Hit
open Set Filter Topology Evolution

variable {f : Evolution ℂ} {F : ℂ → ℂ} {x : ℂ} {t s T : ℝ}

private theorem join (hs : 0 ≤ s) (hst : s < t) (hl : f.live x t)
    (h₁ : AnalyticAt ℝ (trace f) (x,s))
    (h₂ : AnalyticAt ℝ (trace f) (f.run x s,t-s)) :
    AnalyticAt ℝ (trace f) (x,t) := by
  let g (p : ℂ × ℝ) := (f.run p.1 s,p.2-s)
  have ha : AnalyticAt ℝ (fun p : ℂ × ℝ => f.run p.1 s) (x,t) :=
    h₁.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl
  have hg : AnalyticAt ℝ g (x,t) := ha.prod (analyticAt_snd.sub analyticAt_const)
  apply (h₂.comp_of_eq hg rfl).congr
  have hu : ∀ᶠ p : ℂ × ℝ in 𝓝 (x,t), s < p.2 :=
    continuousAt_snd.tendsto.eventually (lt_mem_nhds hst)
  filter_upwards [hu,f.domain.mem_nhds (show (x,t) ∈ {p : ℂ × ℝ | f.live p.1 p.2} from hl)]
    with p hp hv
  have he := f.evolve p.1 s (p.2-s) hs (sub_nonneg.mpr hp.le) (by simpa using hv)
  rw [add_sub_cancel] at he
  exact he.symm

/-- No completeness assumption or analytic extension at negative times is needed. -/
theorem along (hf : f.Solves F) (ht : 0 < T) (hl : f.live x T)
    (ha : ∀ t ∈ Icc 0 T, AnalyticAt ℝ F (f.run x t)) :
    AnalyticAt ℝ (trace f) (x,T) := by
  let K := f.run x '' Icc 0 T
  let S := {p : ℂ × ℝ | 0 < p.2 → AnalyticAt ℝ (trace f) p}
  have hk : IsCompact K := isCompact_Icc.image_of_continuousOn (continuous_run hl)
  have hs : K ×ˢ {(0:ℝ)} ⊆ interior S := by
    rintro ⟨z,t⟩ ⟨⟨u,hu,he⟩,ht⟩
    change t = 0 at ht
    subst t
    change f.run x u = z at he
    subst z
    exact mem_interior_iff_mem_nhds.mpr (short hf (ha u hu))
  obtain ⟨U,V,_,hV,hU,h₀,h⟩ := generalized_tube_lemma hk isCompact_singleton isOpen_interior hs
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h₀ (mem_singleton 0)))
  have step (z : ℂ) (hz : z ∈ K) (v : ℝ) (hv : 0 < v) (hv' : v < δ) :
      AnalyticAt ℝ (trace f) (z,v) := by
    have hh : v ∈ V := hδ (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hv]; exact hv')
    exact (show (z,v) ∈ S from interior_subset (h ⟨hU hz,hh⟩)) hv
  have aux (n : ℕ) (t : ℝ) (ht' : 0 < t) (hu : t ≤ T) (hv : t < n*δ) :
      AnalyticAt ℝ (trace f) (x,t) := by
    induction n generalizing t with
    | zero => simp only [Nat.cast_zero,zero_mul] at hv; exact (ht'.not_ge hv.le).elim
    | succ n ih =>
      by_cases hsmall : t < δ
      · exact step x ⟨0,⟨le_rfl,ht.le⟩,f.start x⟩ t ht' hsmall
      rw [Nat.cast_succ,add_mul,one_mul] at hv
      obtain ⟨s,hs,h'⟩ := exists_between (lt_min (show t-δ < t by linarith)
        (show t-δ < n*δ by linarith))
      obtain ⟨hst,hsn⟩ := lt_min_iff.mp h'
      have hs' : 0 < s := by linarith
      have hst' := hst.le.trans hu
      exact join hs'.le hst (live_mono hl ⟨ht'.le,hu⟩) (ih s hs' hst' hsn)
        (step _ ⟨s,⟨hs'.le,hst'⟩,rfl⟩ _ (sub_pos.mpr hst) (by linarith))
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact aux n T ht le_rfl ((div_lt_iff₀ hd).mp hn)

end Plane.Hit
