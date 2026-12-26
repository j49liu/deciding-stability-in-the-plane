import Plane.ArmQueryRE
import Plane.BranchQuery

/-!
# Uniform decision of polynomial constraints on the punctured zero germ

A chain code and a disjunctive normal form are the only inputs.
For every realization with a nonzero output germ, exactly one of
the two finite searches succeeds.
-/
noncomputable section
namespace Plane.Resolve.Arm.Ask
open Euler Euler.Net Chain AlgebraicSeries BlowupJet Filter Topology

def endpoint (ans : Bool) (z : Code) :=
  (ans = false ∧ Clear z.1.1) ∨ z.1.2.2 = some false ∧
    ∃ m, 0 < m ∧ query machine Nonzero z.1.1 0 m ∧ MarkQuery z.1.2.1 m z.2 ans

theorem endpoint_re (ans : Bool) : REPred (endpoint ans) := by
  apply either (both (Primrec.eq.comp (.const ans) (.const false)).computablePred.to_re
    (Euler.pre clear_re (Primrec.fst.comp .fst)))
  apply both (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
    (.const (some false))).computablePred.to_re
  apply enum_exists
  apply both (Primrec.nat_lt.comp (.const 0) .snd).computablePred.to_re
  have hp := Primrec.fst.comp (Primrec.fst (α := Code) (β := ℕ))
  have he := Primrec.fst.comp (Primrec.snd.comp hp)
  have hm := Euler.pre (markQuery_re ans) (he.pair (Primrec.snd.pair (Primrec.snd.comp .fst)))
  exact both (query_re machine_re nonzero_re (Primrec.fst.comp hp) (.const 0) .snd) hm

theorem endpoint_correct (ans : Bool) : Correct ans (endpoint ans) := by
  intro p A F v h Q
  obtain ⟨N,hN,hx⟩ := h.raw
  have hz : Clear p.1 ↔ F 0 ≠ 0 := by
    rw [Clear,query_nonzero h.coef,h.exp.center]
  constructor
  · rintro (⟨rfl,hc⟩|⟨he,m,hm,hr,hq⟩)
    · have hn := hz.mp hc
      exact ⟨.inl hn,by simp [miss_clear (a := p.2.2) (P := Q.test v) h.exp hn]⟩
    obtain ⟨ψ,hψ,h0,hv,_,hb⟩ := (markQuery_iff h.system hN ans).mp hq
    rw [he] at hx
    have hg : Mark A F m ψ :=
      ⟨hm,(query_nonzero h.coef _ _).mp hr,hψ,h0,(hx.vanish_iff h.exp hψ h0 m).mp hv⟩
    refine ⟨.inr ⟨he,m,ψ,hg⟩,?_⟩
    rw [he,miss_graph h.exp hg]
    exact hb
  rintro ⟨hd,ha⟩
  rcases hd with hn|⟨he,m,ψ,hg⟩
  · have hf : ans = false := by
      cases ans
      · rfl
      exact (ha.mp rfl (miss_clear h.exp hn)).elim
    exact .inl ⟨hf,hz.mpr hn⟩
  rw [he] at hx
  rw [he,miss_graph h.exp hg] at ha
  exact .inr ⟨he,m,hg.pos,(query_nonzero h.coef _ _).mpr hg.regular,
    (markQuery_iff h.system hN ans).mpr
      ⟨ψ,hg.analytic,hg.zero,(hx.vanish_iff h.exp hg.analytic hg.zero m).mpr hg.vanish,
        hg.named h.exp hx,ha⟩⟩

end Plane.Resolve.Arm.Ask

namespace Plane.Chain
open Euler Euler.Net Resolve.Arm.Ask Filter Topology

def queryAnswer (b : Bool) : ℕ × Query → Prop := result b (endpoint b)

theorem queryAnswer_re (b : Bool) : REPred (queryAnswer b) :=
  result_re b (endpoint_re b)

variable {e : ℕ} {v : ℕ → Pt → ℝ} {F : Pt → Pt}

theorem System.queryAnswer_iff (h : System e v)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, F z k = value (fun i => v i z) (field e k))
    (hn : ¬ F =ᶠ[𝓝 0] 0) (Q : Query) (b : Bool) :
    queryAnswer b (e,Q) ↔ (b = true ↔
      ∃ᶠ z in 𝓝[≠] (0:Pt), F z = 0 ∧ Holds (fun i => v i z) Q) :=
  result_iff (endpoint_correct b) h he hn Q

/-- The computation may be partial on invalid inputs or zero germs. -/
theorem query_decision :
    ∃ k : ℕ × Query → Part Bool, Partrec k ∧
      ∀ {e : ℕ} {v : ℕ → Pt → ℝ} {F : Pt → Pt}, System e v →
        (∀ᶠ z in 𝓝 (0:Pt), ∀ j, F z j = value (fun i => v i z) (field e j)) →
        (¬ F =ᶠ[𝓝 0] 0) → ∀ Q, ∃ b ∈ k (e,Q),
          (b = true ↔ ∃ᶠ z in 𝓝[≠] (0:Pt), F z = 0 ∧ Holds (fun i => v i z) Q) := by
  have hy := queryAnswer_re true
  have hn := queryAnswer_re false
  unfold REPred at hy hn
  obtain ⟨k,hk,hs⟩ := Partrec.merge' (hy.map (Computable.const true).to₂)
    (hn.map (Computable.const false).to₂)
  refine ⟨k,hk,?_⟩
  intro e v F h he hne Q
  have hh := hs (e,Q)
  have dom (p : Prop) : (Part.assert p fun _ => Part.some ()).Dom ↔ p := by
    simp [Part.dom_iff_mem,Part.mem_assert_iff]
  simp [dom,Part.mem_map_iff,Part.mem_assert_iff,Part.mem_some_iff,
    h.queryAnswer_iff he hne] at hh
  have hd : (k (e,Q)).Dom := by
    apply hh.2.mpr
    by_cases hQ : ∃ᶠ z in 𝓝[≠] (0:Pt), F z = 0 ∧ Holds (fun i => v i z) Q
    · exact .inl hQ
    exact .inr (by simpa using hQ)
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp hd
  refine ⟨b,hb,?_⟩
  cases b
  · simpa using hh.1.1 hb
  simpa using hh.1.2 hb

theorem query_decidesOn {D : ℕ → Prop} {E : ℕ → ℕ} {Q : ℕ → Query}
    {V : ℕ → ℕ → Pt → ℝ} {X : ℕ → Pt → Pt} (hE : Primrec E) (hQ : Primrec Q)
    (hs : ∀ a, D a → System (E a) (V a))
    (he : ∀ a, D a → ∀ᶠ z in 𝓝 (0:Pt), ∀ k, X a z k = value (fun i => V a i z) (field (E a) k))
    (hn : ∀ a, D a → ¬ X a =ᶠ[𝓝 0] 0) :
    Search.DecidesOn D (fun a =>
      ∃ᶠ z in 𝓝[≠] (0:Pt), X a z = 0 ∧ Holds (fun i => V a i z) (Q a)) := by
  apply Search.race (Euler.pre (queryAnswer_re true) (hE.pair hQ))
    (Euler.pre (queryAnswer_re false) (hE.pair hQ))
  intro a ha
  simp only [(hs a ha).queryAnswer_iff (he a ha) (hn a ha),true_iff,Bool.false_eq_true,
    false_iff,and_self]

end Plane.Chain
