import Plane.ShearJetRE

/-!
# Effective straightening of a marked branch

The compiler takes a Taylor program and an implicit branch certificate.
It returns another Taylor program in the same numbering. Integer ray
samples determine each homogeneous row by interpolation.
-/
noncomputable section
namespace Plane.Foliate.ShearJet
open Euler.Net Filter Topology AlgebraicSeries BlowupJet Finset
open Focal.Exact (algebraicNames algebraic_range)
open Isolates (atIndex Coeff)
open Resolve (Jet Expansion)

def recode (e l : ℕ) (Q : Chain.Poly) (a : ℕ) :=
  compile graph_re (Nat.pair e (Branch.encode l Q [] a))

theorem recode_pr {α : Type} [Primcodable α] {e l a : α → ℕ} {Q : α → Chain.Poly}
    (he : Primrec e) (hl : Primrec l) (hq : Primrec Q) (ha : Primrec a) :
    Primrec (fun z => recode (e z) (l z) (Q z) (a z)) :=
  (compile_pr graph_re).comp (Primrec₂.natPair.comp he (Branch.encode_pr hl hq (.const []) ha))

variable {e d l a : ℕ} {A B : Jet} {F : Pt → Pt} {ψ : ℝ → ℝ} {Q : Chain.Poly}
    {v : ℕ → Pt → ℝ} {P : Pt → ℝ}

theorem check_iff (he : Coefficients machine e A) (hf : Expansion A F)
    (h : Implicit d ψ) (hb : Expansion B (sheared F ψ)) (n s Y : ℕ) :
    Check e d n s Y ↔ ∀ k, row Y n s k = rowSum B n s k := by
  constructor
  · rintro ⟨T,u,w,ht,h₀,h₁⟩ k
    rw [← ht.correct he hf h hb]
    fin_cases k
    · exact h₀.symm
    exact h₁.symm
  intro hc
  obtain ⟨T,u,w,ht⟩ := data_exists he h n s
  exact ⟨T,u,w,ht,(ht.correct he hf h hb 0).trans (hc 0).symm,
    (ht.correct he hf h hb 1).trans (hc 1).symm⟩

theorem algebraic (he : Coefficients machine e A) (hf : Expansion A F)
    (h : Implicit d ψ) (hb : Expansion B (sheared F ψ)) (i j : ℕ) (k : Fin 2) :
    IsAlgebraic ℚ (B (i,j) k) := by
  let n := i+j
  have hs (s : ℕ) : IsAlgebraic ℚ (rowSum B n s k) := by
    obtain ⟨T,u,w,ht⟩ := data_exists he h n s
    obtain ⟨f,_,hv⟩ := sample_known (α := ℕ) (.const T) (.const u) (.const w) (.const n) k
    exact (algebraic_range _).mp ⟨f 0,(hv 0).trans (ht.correct he hf h hb k)⟩
  simpa [n] using Chain.interpolate n (fun l => B (n-l,l) k) hs j (by unfold n; omega)

theorem graph_coeff (he : Coefficients machine e A) (hf : Expansion A F)
    (h : Implicit d ψ) (hb : Expansion B (sheared F ψ)) :
    Coefficients graph (Nat.pair e d) B := by
  constructor
  · intro i j
    let n := i+j
    have names (l : ℕ) : ∃ a : Coeff, vector a = B (n-l,l) := by
      obtain ⟨x,hx⟩ := (algebraic_range _).mpr (algebraic he hf h hb (n-l) l 0)
      obtain ⟨y,hy⟩ := (algebraic_range _).mpr (algebraic he hf h hb (n-l) l 1)
      refine ⟨(x,y),funext fun k => ?_⟩
      fin_cases k
      · exact hx
      exact hy
    choose v hv using names
    let t : List Coeff := List.ofFn fun a : Fin ((n+1)^2) => v a.val.unpair.2
    have ht (l : ℕ) (hl : l ≤ n) :
        vector (atIndex (Encodable.encode t) n l) = B (n-l,l) := by
      have hlt : Nat.pair n l < (n+1)^2 := by
        simpa [max_eq_left hl] using Nat.pair_lt_max_add_one_sq n l
      simpa only [atIndex,Isolates.row,t,Encodable.encodek,List.getD_eq_getElem?_getD,
        List.getElem?_ofFn,dite_eq_left hlt,Option.getD_some,Nat.unpair_pair] using hv l
    refine ⟨_,Encodable.encode t,rfl,fun s _ => ?_⟩
    rw [Nat.unpair_pair]
    apply (check_iff he hf h hb n s _).mpr
    intro k
    apply sum_congr rfl
    intro l hl
    rw [ht l (Nat.le_of_lt_succ (mem_range.mp hl))]
  intro i j c hh
  obtain ⟨Y,rfl,hY⟩ := hh
  rw [Nat.unpair_pair] at hY
  funext k
  have hv := Chain.grid (n := i+j) (j := j)
    (u := fun l => vector (atIndex Y (i+j) l) k) (v := fun l => B (i+j-l,l) k)
    (fun s hs => (check_iff he hf h hb _ _ _).mp (hY s hs) k) (by omega)
  simpa using hv

theorem coefficients (he : Coefficients machine e A) (hf : Expansion A F)
    (h : Branch.Chart l Q a v P ψ) (hb : Expansion B (sheared F ψ)) :
    Coefficients machine (recode e l Q a) B :=
  (BlowupJet.recode graph_re).mpr (graph_coeff he hf (implicit_of_chart h) hb)

end Plane.Foliate.ShearJet
