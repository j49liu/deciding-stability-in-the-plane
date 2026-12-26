import Plane.ResolveSearch

/-! # Correctness and termination of the search for the zero resolution -/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries BlowupJet Focal.Exact BlowupRoots

variable {A : Jet} {e m t n : ℕ} {F : Pt → Pt}

theorem cover_exists (he : Coefficients machine e A)
    (ht : Isolates.Valid machine e m t) (ho : Order A m) (s : Bool) :
    ∃ L, Cover m t s L := by
  obtain ⟨k,hk⟩ := ho.polynomial s
  obtain ⟨b,L,hL⟩ := exists_test hk (slope_degree A m s k) (slope_alg he m s k)
  refine ⟨L,b,?_⟩
  rw [slope_read he ht,slope_read he ht]
  fin_cases k
  · exact .inl hL
  · exact .inr hL

theorem complete (he : Coefficients machine e A) (h : Tree A F n) : search n e := by
  induction h generalizing e with
  | @leaf A F n hf hu =>
    have hc : Clear e := (query_nonzero he 0 0).mpr (by rw [← hf.center];exact hu)
    cases n with
    | zero => exact hc
    | succ n => exact Or.inl hc
  | @split A F n m hf hz ho _ G _ _ ih =>
    obtain ⟨t,ht⟩ := table_exists he m
    have hs (s : Bool) : Side (search n) e m t s := by
      obtain ⟨w,hw⟩ := cover_exists he ht ho s
      exact ⟨w,hw,fun i _ => ih s _ (program_step he ho s _)⟩
    rw [search]
    exact .inr ⟨(query_zero he 0 0).mpr (hf.center.symm.trans hz),
      m,(program_order he).mpr ho,t,ht,hs false,hs true⟩

theorem sound (he : Coefficients machine e A) (hf : Expansion A F) (h : search n e) :
    Tree A F n := by
  induction n generalizing e A F with
  | zero =>
    exact Tree.leaf hf (by rw [hf.center];exact (query_nonzero he 0 0).mp h)
  | succ n ih =>
    rw [search] at h
    rcases h with hu|⟨hz,m,ho,t,ht,hf₀,hf₁⟩
    · exact Tree.leaf hf (by rw [hf.center];exact (query_nonzero he 0 0).mp hu)
    have ho := (program_order he).mp ho
    have hs (s : Bool) : Side (search n) e m t s := by
      cases s
      · exact hf₀
      · exact hf₁
    choose G hg hstep using hf.step ho
    refine Tree.split hf (hf.center.trans ((query_zero he 0 0).mp hz)) ho ho.finite G hstep ?_
    intro s c
    by_cases h₀ : child A m s c (0,0) = 0
    · obtain ⟨w,hw,hw'⟩ := hs s
      obtain ⟨r,hr,rfl⟩ := hw.mem he ht h₀
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
      have hq := hw' i hi
      rw [List.getD_eq_getElem _ _ hi] at hq
      exact ih (program_step he ho s _) (hg s _) hq
    · exact Tree.leaf (hg s c) (by rw [(hg s c).center];exact h₀)

/-- One enumerable graph searches for the height. No convergence
modulus, growth exponent, or bound on the number of charts is input. -/
theorem effective {g : Isolates.Graph} (hg : Isolates.Enumerable g) :
    ∃ R : ℕ → ℕ → Prop, Scalar.Enumerable R ∧
      ∀ {e A F}, Coefficients g e A → Expansion A F →
        (∀ n, R e n ↔ Tree A F n) ∧ (Isolates.Isolated F → ∃ n, R e n) := by
  refine ⟨fun e n => search n (BlowupJet.compile hg e),
    use_re .snd ((compile_pr hg).comp .fst) search_re,?_⟩
  intro e A F he hf
  have hc := (recode hg).mpr he
  refine ⟨fun _ => ⟨sound hc hf,complete hc⟩,fun hi => ?_⟩
  obtain ⟨n,hn⟩ := principalize hf hi
  exact ⟨_,complete hc hn⟩

end Plane.Resolve
