import Plane.ReturnLocal

/-!
# Closing a finite circuit of section passages

A passage is a graph, possibly written with the variables exchanged.
Each section has one free coordinate, with the last passage returning
to the initial coordinate. Finiteness applies to isolated solutions of
this full system. No transition needs an analytic extension to zero.
-/

namespace Plane.Return
open Filter Set Topology

structure Passage where
  graph : ℝ → ℝ → Prop
  unique : ∀ {x y z}, graph x y → graph x z → y = z

def Passage.forward (U : Set ℝ) (p : ℝ → ℝ) : Passage where
  graph x y := x ∈ U ∧ p x = y
  unique h k := h.2.symm.trans k.2

def Passage.reverse (U : Set ℝ) (p : ℝ → ℝ) (h : InjOn p U) : Passage where
  graph x y := y ∈ U ∧ p y = x
  unique a b := h a.1 b.1 (a.2.trans b.2.symm)

structure PassageSystem (n : ℕ) where
  edge : Fin n → Passage
  last : Passage

namespace PassageSystem
variable {n : ℕ} (S : PassageSystem n) {P : ℝ → ℝ} {a : ℝ}

def Path (x : Fin (n+1) → ℝ) (y : ℝ) : Prop :=
  (∀ j : Fin n, (S.edge j).graph (x j.castSucc) (x j.succ)) ∧
    S.last.graph (x (Fin.last n)) y

def solutions : Set (Fin (n+1) → ℝ) := {x | S.Path x (x 0)}

def isolated : Set (Fin (n+1) → ℝ) :=
  {x | x ∈ S.solutions ∧ ∀ᶠ y in 𝓝[≠] x, y ∉ S.solutions}

def Realizes (P : ℝ → ℝ) := Near fun r => ∃ x, x 0 = r ∧ S.Path x (P r)

theorem unique {x x' : Fin (n+1) → ℝ} {y y' : ℝ}
    (h : S.Path x y) (h' : S.Path x' y') (hx : x 0 = x' 0) : x = x' ∧ y = y' := by
  have he : x = x' := by
    funext j
    induction j using Fin.induction with
    | zero => exact hx
    | succ i ih => exact (S.edge i).unique (h.1 i) (ih.symm ▸ h'.1 i)
  subst x'
  exact ⟨rfl,S.last.unique h.2 h'.2⟩

theorem injection : InjOn (fun x => x 0) S.solutions :=
  fun _ h _ h' he => (S.unique h h' he).1

/-- An isolated root of the displacement gives an isolated solution
by continuity of projection and uniqueness at each section. -/
theorem isolated_lift {r : ℝ} (hf : P r = r)
    (hi : ∀ᶠ t in 𝓝[≠] r, P t ≠ t)
    (h : ∀ᶠ t in 𝓝 r, ∃ x, x 0 = t ∧ S.Path x (P t)) :
    r ∈ (fun x => x 0) '' S.isolated := by
  obtain ⟨x,he,hx⟩ := h.self_of_nhds
  have hx' : x ∈ S.solutions := by
    change S.Path x (x 0)
    rwa [he,← hf]
  refine ⟨x,⟨hx',?_⟩,he⟩
  have ht : Tendsto (fun y : Fin (n+1) → ℝ => y 0) (𝓝 x) (𝓝 r) :=
    he ▸ (continuous_apply 0).continuousAt
  have hh : ∀ᶠ t in 𝓝 r, t ≠ r → P t ≠ t := eventually_nhdsWithin_iff.mp hi
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ht.eventually (h.and hh))] with y hy hp hsol
  obtain ⟨z,hz,hz'⟩ := hp.1
  have hne : y 0 ≠ r := fun e => hy (S.injection hsol hx' (e.trans he.symm))
  exact hp.2 hne (S.unique hz' hsol hz).2

theorem no_isolated_roots (h : S.Realizes P) (hf : S.isolated.Finite) :
    Near (fun r => P r = r → ¬ (∀ᶠ u in 𝓝[≠] r, P u ≠ u)) := by
  obtain ⟨b,hb,hs⟩ := h
  let K := (fun x => x 0) '' S.isolated
  have hk : (K \ {0}).Finite := (hf.image _).sdiff
  rw [near_iff]
  have he : (0 : ℝ) ∈ (K \ {0})ᶜ := by simp
  filter_upwards [Ioo_mem_nhdsGT hb,
    mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds he)] with r hr hK hfix hne
  exact hK ⟨S.isolated_lift hfix hne ((isOpen_Ioo.eventually_mem hr).mono hs),hr.1.ne'⟩

theorem alternative (g : Germ P a) (ha : AnalyticOnNhd ℝ P (Ioo 0 a))
    (h : S.Realizes P) (hf : S.isolated.Finite) :
    (∀ r ∈ Ioo 0 a, P r = r) ∨ Near (fun r => P r ≠ r) := by
  by_cases hid : ∀ r ∈ Ioo 0 a, P r = r
  · exact .inl hid
  right
  rw [near_iff]
  filter_upwards [Ioo_mem_nhdsGT g.radius,near_iff.mp (S.no_isolated_roots h hf)]
    with r hr hne hfix
  rcases (ha r hr).eventually_eq_or_eventually_ne analyticAt_id with hh|hh
  · have hid' := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      isPreconnected_Ioo hr hh
    exact hid fun _ hy => hid' hy
  exact hne hfix hh

theorem signs (g : Germ P a) (ha : AnalyticOnNhd ℝ P (Ioo 0 a))
    (h : S.Realizes P) (hf : S.isolated.Finite) :
    (∀ r ∈ Ioo 0 a, P r = r) ∨ Near (fun r => P r < r) ∨ Near (fun r => r < P r) :=
  (S.alternative g ha h hf).imp_right g.dichotomy

end PassageSystem
end Plane.Return
