import Plane.PoleDecideDataSeries

/-! # The coefficient graph for a pair of effective scalar expansions -/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational.Data
open Euler Euler.Net AlgebraicSeries Filter Topology Finset
open Focal.Exact (algebraicNames Known)

private def query (A : ℕ → Index → Pt) : Isolates.Graph :=
  fun e i j a => algebraicNames.val a.1 = A e (i,j) 0 ∧
    algebraicNames.val a.2 = A e (i,j) 1

private theorem enumerable {A : ℕ → Index → Pt}
    (hk : ∀ k, algebraicNames.Known (fun p : ℕ × Index => A p.1 p.2 k)) :
    Isolates.Enumerable (query A) := by
  have ht := Primrec.snd (α := ℕ) (β := ℕ × ℕ × Isolates.Coeff)
  have h := Primrec.snd.comp ht
  have hp := Primrec.fst.pair ((Primrec.fst.comp ht).pair (Primrec.fst.comp h))
  have ha := Primrec.snd.comp h
  exact both ((Known.code _ (Primrec.fst.comp ha)).eq_re ((hk 0).comp hp))
    ((Known.code _ (Primrec.snd.comp ha)).eq_re ((hk 1).comp hp))

private theorem exact_coeff {A : ℕ → Index → Pt}
    (hk : ∀ k, algebraicNames.Known (fun p : ℕ × Index => A p.1 p.2 k)) (e : ℕ) :
    Coefficients (query A) e (A e) := by
  constructor
  · intro i j
    obtain ⟨f,_,hf⟩ := hk 0
    obtain ⟨g,_,hg⟩ := hk 1
    exact ⟨(f (e,i,j),g (e,i,j)),hf _,hg _⟩
  · intro i j a ha
    funext k
    fin_cases k
    · exact ha.1
    · exact ha.2

theorem untailed {F : ℕ → Pt → Pt} (hz : ∀ e, F e 0 = 0)
    (h : ∀ k : Fin 2, Rep (fun e z => F e z k)) :
    ∃ g, Isolates.Enumerable g ∧ ∀ e, ∃ A, Guess.Untailed g e A (F e) := by
  choose B hb hs using h
  let A (e : ℕ) (p : Index) : Pt := fun k => B k e p
  have hk : ∀ k, algebraicNames.Known (fun p : ℕ × Index => A p.1 p.2 k) := hb
  refine ⟨query A,enumerable hk,fun e => ⟨A e,exact_coeff hk e,hz e,?_⟩⟩
  have hc : Continuous R := by unfold R;fun_prop
  have hu : ∀ᶠ z in 𝓝 (0:Pt), R z < 1 :=
    (hc.tendsto 0).eventually (gt_mem_nhds (by simp [R]))
  filter_upwards [hu] with z hz
  apply tendsto_pi_nhds.mpr
  intro k
  have he : HasSum (fun p => term (A e) z p k) (F e z k) := hs k e z hz
  simp only [Finset.sum_apply]
  exact he

end Plane.Evolution.PolynomialChart.Rational.Data
