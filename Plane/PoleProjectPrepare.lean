import Plane.PoleProjectSquare
import Plane.PoleProjectFiber

/-! # A finite projection certificate when no algebraic pair is a zero -/
noncomputable section
namespace Plane.Isolates.Level.Project
open Polynomial Set
open BlowupJet.Axis (Labels)

def Safe (p : Code) := ∀ t : ℝ, t ≠ 0 → IsAlgebraic ℚ t →
    ∀ u ∈ unit, IsAlgebraic ℚ u → run p t u ≠ 0

variable {p : Code}

theorem Safe.edges (h : Safe p) :
    (represent p).eval 0 ≠ 0 ∧ (represent p).eval 1 ≠ 0 := by
  have h₀ := h 1 one_ne_zero isAlgebraic_one 0 (left_mem_Icc.mpr zero_le_one) isAlgebraic_zero
  have h₁ := h 1 one_ne_zero isAlgebraic_one 1 (right_mem_Icc.mpr zero_le_one) isAlgebraic_one
  let f := eval₂RingHom κ (1:ℝ)
  constructor
  · intro he
    apply h₀
    change eval₂ f 0 (represent p) = 0
    simpa only [_root_.map_zero,he] using (eval₂_at_apply (p := represent p) f 0)
  · intro he
    apply h₁
    change eval₂ f 1 (represent p) = 0
    simpa only [_root_.map_one,_root_.map_zero,he] using (eval₂_at_apply (p := represent p) f 1)

theorem Safe.reduce (h : Safe p) :
    ∃ q d : Code, ∃ n : ℕ, Squarefree (represent q) ∧ Safe q ∧
      ∀ t u, run q t u ^ n = run p t u * run d t u := by
  have hn : represent p ≠ 0 := fun he => h.edges.1 (by rw [he,eval_zero])
  obtain ⟨Q,n,hs,⟨D,hD⟩,⟨E,hE⟩⟩ := exists_squarefree_dvd_pow_of_ne_zero hn
  obtain ⟨q,rfl⟩ := onto Q
  obtain ⟨d,rfl⟩ := onto E
  refine ⟨q,d,n,hs,?_,?_⟩
  · intro t ht ha u hu hb hz
    apply h t ht ha u hu hb
    unfold run at *
    rw [hD,_root_.map_mul,hz,zero_mul]
  intro t u
  unfold run
  rw [← _root_.map_pow,hE,_root_.map_mul]


theorem project_of_edges (h₀ : (represent p).eval 0 ≠ 0) (h₁ : (represent p).eval 1 ≠ 0)
    (hs : Squarefree (represent p)) :
    ∃ (A B r : Code) (L : Labels), CheckRegular p A B r 0 ∧
      Roots (weight r) (fun t => run r t 0) L := by
  obtain ⟨U,V,Z,hz,he⟩ := eliminate (FractionRing K[X]) hs h₀ h₁
  obtain ⟨A,rfl⟩ := onto U
  obtain ⟨B,rfl⟩ := onto V
  obtain ⟨r,hr⟩ := onto (C Z)
  have hn : ∃ t, run r t 0 ≠ 0 := by
    by_contra! hn
    apply (Polynomial.map_ne_zero_iff κ.injective).mpr hz
    apply Polynomial.funext
    intro t
    have hh := hn t
    rw [run,hr,ev_C] at hh
    rw [eval_zero,eval_map]
    exact hh
  obtain ⟨L,hl⟩ := roots_exists (Degree.code r 0).2
    (fun i => run_alg r (isAlgebraic_natCast i) isAlgebraic_zero) hn
  refine ⟨A,B,r,L,?_,hl⟩
  intro i _ j _
  have hv := congrArg (ev (i:ℝ) (j:ℝ)) he
  erw [critical,_root_.map_add,_root_.map_mul,_root_.map_mul,_root_.map_mul,_root_.map_mul,
    ev_X,_root_.map_sub (ev (i:ℝ) (j:ℝ)) 1 X,map_one (ev (i:ℝ) (j:ℝ)),ev_X,ev_C] at hv
  simp only [Regular,run,slope,hr,ev_C,pow_zero,one_mul]
  exact hv

theorem Safe.project (h : Safe p) (hs : Squarefree (represent p)) :
    ∃ (A B r : Code) (L : Labels), CheckRegular p A B r 0 ∧
      Roots (weight r) (fun t => run r t 0) L :=
  project_of_edges h.edges.1 h.edges.2 hs

end Plane.Isolates.Level.Project
