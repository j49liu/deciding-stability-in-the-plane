import Plane.ResolveRank

/-!
# Principalization of isolated real zeros

The height counts blow-ups along one chain of centers. Both charts are
allowed, including their overlap. At a split only finitely many slopes
can lead to another split.
-/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries BlowupJet Filter Topology

inductive Tree : Jet → (Pt → Pt) → ℕ → Prop where
  | leaf {A F n} (expansion : Expansion A F) (unit : F 0 ≠ 0) : Tree A F n
  | split {A F n m} (expansion : Expansion A F) (zero : F 0 = 0) (order : Order A m)
      (finite : ∀ s : Bool, {c : ℝ | child A m s c (0,0) = 0}.Finite)
      (G : Bool → ℝ → Pt → Pt)
      (factor : ∀ s c, ∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G s c z)
      (next : ∀ s c, Tree (child A m s c) (G s c) n) : Tree A F (n+1)

variable {A : Jet} {F : Pt → Pt} {m d e a b n : ℕ}

theorem Tree.expansion (h : Tree A F n) : Expansion A F := by
  cases h <;> assumption

theorem Bound.jet (h : Bound F false d e)
    (ha : Contact A true d a) (hb : Contact A false e b) (hf : Expansion A F)
    (hz : F 0 = 0) : A ≠ 0 := by
  have hp := h.pos hf.analytic.continuousAt hz
  intro he
  rcases d.eq_zero_or_pos with rfl|hd
  · obtain ⟨i,_,hi⟩ := hb (by omega)
    exact hi (congrFun he _)
  · obtain ⟨i,_,hi⟩ := ha hd
    exact hi (congrFun he _)

theorem bounded (hf : Expansion A F) (h : Bound F false d e)
    (ha : Contact A true d a) (hb : Contact A false e b) (hn : a*d+b*e ≤ n) :
    Tree A F n := by
  induction n generalizing A F d e a b with
  | zero =>
    refine Tree.leaf hf (fun hz => ?_)
    obtain ⟨m,ho⟩ := order_exists (h.jet ha hb hf hz)
    have hp := h.pos hf.analytic.continuousAt hz
    have hl := ho.decrease (s := false) (hf.center.symm.trans hz) ha hb hp 0
    omega
  | succ n ih =>
    by_cases hz : F 0 = 0
    · obtain ⟨m,ho⟩ := order_exists (h.jet ha hb hf hz)
      have h₀ := hf.center.symm.trans hz
      have hp := h.pos hf.analytic.continuousAt hz
      choose G hg' ht' using hf.step ho
      refine Tree.split hf hz ho ho.finite G ht' ?_
      intro s c
      have hg := hg' s c
      have ht := ht' s c
      cases s
      · exact ih hg (h.step ht) (ho.contact _ _ _) (hb.step ho c)
          (by have hw := ho.decrease (s := false) h₀ ha hb hp c; omega)
      · exact ih hg (h.flip.step ht) (ho.contact _ _ _) (ha.step ho c)
          (by have hw := ho.decrease (s := true) h₀ hb ha (by omega) c; omega)
    · exact Tree.leaf hf hz

theorem Expansion.nonzero (h : Expansion A F) (hi : Isolates.Isolated F) : A ≠ 0 := by
  obtain ⟨_,r,hr,hs⟩ := hi
  obtain ⟨u,hu,hf⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hr hu)
  let z : Pt := ![t,t]
  have hn : ‖z‖ = t := by simp [norm_point,z,abs_of_pos ht]
  have hz := hf (y := z) (by rw [dist_zero_right,hn]; exact (lt_min_iff.mp ht').2)
  intro ha
  have he : F z = 0 := hz.unique (by
    rw [show term A z = 0 by funext p; simp [ha,term]]
    exact hasSum_zero)
  have he' := hs z (hn.trans_lt (lt_min_iff.mp ht').1) he
  exact ht.ne' (congrFun he' 0)

/-- The upper bound counts the compulsory first blow-up. -/
theorem height (hf : Expansion A F) (hz : F 0 = 0) (ho : Order A m)
    {N : ℕ} {l : ℝ} (hl : 0 < l) (hg : Isolates.Lower F N l) :
    Tree A F (m*(N-m)+1) := by
  choose G hp ht using hf.step ho
  refine Tree.split hf hz ho ho.finite G ht ?_
  intro s c
  have h := (initial hl hg s).step (ht s c)
  have hc : Contact (child A m s c) false (keep c 0) 0 := by simp [Contact,keep]
  exact bounded (hp s c) h (ho.contact _ _ _) hc (by simp)

theorem principalize (hf : Expansion A F) (hi : Isolates.Isolated F) :
    ∃ n, Tree A F (n+1) := by
  obtain ⟨m,ho⟩ := order_exists (hf.nonzero hi)
  obtain ⟨N,l,hl,hg⟩ := Isolates.lojasiewicz F hf.analytic hi
  exact ⟨_,height hf hi.1 ho hl hg⟩

end Plane.Resolve
