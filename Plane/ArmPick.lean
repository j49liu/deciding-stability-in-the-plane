import Plane.ArmTerms
import Plane.ChainCompiler

/-! # Choosing a direction of finite order in a nonzero analytic germ -/

noncomputable section
namespace Plane.Chain
open Euler Euler.Net Filter Topology Focal.Exact
open Escape (coords)

def Pick (e s m : ℕ) := sample e s 0 m ≠ 0 ∨ sample e s 1 m ≠ 0

theorem pick_re : REPred (fun p : ℕ × ℕ × ℕ => Pick p.1 p.2.1 p.2.2) := by
  have h (k : Fin 2) := (sample_known (α := ℕ × ℕ × ℕ) .fst
    (Primrec.fst.comp .snd) k (Primrec.snd.comp .snd)).ne_re (Known.zero _)
  exact either (h 0) (h 1)

variable {e s m : ℕ} {X : ℂ → ℂ}

/-- At order m it suffices to test the first m+1 integer slopes. -/
theorem Represents.pick_grid (h : Represents e (pointField X)) (hn : ¬ X =ᶠ[𝓝 0] 0) :
    ∃ s m, s ≤ m ∧ Pick e s m := by
  obtain ⟨A,_,hf⟩ := h.coefficients
  have hs := h.samples hf
  by_contra! hnone
  have hall (s m : ℕ) (hl : s ≤ m) (k : Fin 2) : sample e s k m = 0 := by
    by_contra hh
    apply hnone s m hl
    fin_cases k
    · exact .inl hh
    · exact .inr hh
  have hz : A = 0 := by
    funext ⟨i,j⟩ k
    let n := i+j
    have hv (s : ℕ) (hl : s < n+1) :
        ∑ l ∈ Finset.range (n+1), (s:ℝ)^l * A (n-l,l) k =
        ∑ l ∈ Finset.range (n+1), (s:ℝ)^l * 0 := by
      simp only [mul_zero,Finset.sum_const_zero]
      exact (mul_eq_zero.mp ((hs s k n).symm.trans (hall s n (Nat.le_of_lt_succ hl) k))).resolve_left
        (by positivity)
    simpa [n] using grid (n := n) (u := fun l => A (n-l,l) k)
      (v := fun _ => 0) hv (j := j) (by unfold n; omega)
  apply hn
  have ht : Tendsto coords (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using (coords.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually hf] with z he
  have he' : pointField X (coords z) = 0 := he.unique (by
    rw [show AlgebraicSeries.term A (coords z) = 0 by funext p; simp [hz,AlgebraicSeries.term]]
    exact hasSum_zero)
  simpa using he'

theorem Represents.pick_exists (h : Represents e (pointField X)) (hn : ¬ X =ᶠ[𝓝 0] 0) :
    ∃ s m, Pick e s m := by
  obtain ⟨s,m,_,hp⟩ := h.pick_grid hn
  exact ⟨s,m,hp⟩

theorem Represents.sample_diff (h : Represents e (pointField X)) (ha : AnalyticAt ℝ X 0)
    (s m : ℕ) (k : Fin 2) :
    sample e s k m = coords (Sector.diff X (slope s) m 0) k := by
  obtain ⟨v,hv,he⟩ := h
  have h0 := (jetTerm_correct hv he ha s m).self_of_nhds k
  rw [map_zero,eval,show atPoint v 0 = initial e from funext hv.init] at h0
  exact h0

theorem Represents.pick (h : Represents e (pointField X)) (ha : AnalyticAt ℝ X 0)
    (hp : Pick e s m) : Sector.diff X (slope s) m 0 ≠ 0 := by
  intro hz
  simp [Pick,h.sample_diff ha,hz] at hp

end Plane.Chain
