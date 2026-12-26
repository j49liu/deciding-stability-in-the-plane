import Plane.TaylorShearSample

/-! # Interpolation for the shear of an implicit Taylor graph -/
noncomputable section
namespace Plane.Foliate.TaylorShear
open Euler Euler.Net Filter Topology AlgebraicSeries BlowupJet Finset
open Focal.Exact (algebraicNames Known algebraic_range)
open Isolates (atIndex Coeff at_pr)
open Resolve (Jet Expansion)
open ShearJet (sample rowSum row sample_known row_known adjust_re)

def Check (g : Isolates.Graph) (e d n s Y : ℕ) :=
  ∃ T u w, Data g e d n s T u w ∧
    sample T u w n 0 = row Y n s 0 ∧ sample T u w n 1 = row Y n s 1

def graph (g : Isolates.Graph) : Isolates.Graph := fun p i j c =>
  ∃ Y, atIndex Y (i+j) j = c ∧ ∀ s < i+j+1, Check g p.unpair.1 p.unpair.2 (i+j) s Y

variable {g : Isolates.Graph}
section
variable {α : Type} [Primcodable α] {T u w Y n s e d : α → ℕ}

theorem fits_re (hg : Isolates.Enumerable g) (hd : Primrec d) (hn : Primrec n) (hu : Primrec u) :
    REPred (fun x => Fits g (d x) (n x) (u x)) := by
  apply enum_exists
  have hm := hn.comp (Primrec.fst (β := ℕ))
  have hv := hu.comp (Primrec.fst (β := ℕ))
  apply both (table_re hg (hd.comp .fst) (Primrec.nat_add.comp hm hm) .snd)
  apply both (Curve.powers_re hv hm)
  apply both ((Curve.entry_known hv (.const 1) (.const 0)).eq_re (Known.zero _))
  apply enum_all (Primrec.succ.comp hm)
  exact (Curve.value_known (Primrec.snd.comp .fst) (Known.one _) (hv.comp .fst)
    1 .snd).eq_re (Known.zero _)

theorem data_re (hg : Isolates.Enumerable g) (he : Primrec e) (hd : Primrec d) (hn : Primrec n) (hs : Primrec s)
    (hT : Primrec T) (hu : Primrec u) (hw : Primrec w) :
    REPred (fun x => Data g (e x) (d x) (n x) (s x) (T x) (u x) (w x)) := by
  have hm := Primrec.succ.comp hn
  exact both (table_re machine_re he (Primrec.nat_add.comp hm hm) hT)
    (both (fits_re hg hd hm hu) (adjust_re hu hs hm hw))

theorem check_re (hg : Isolates.Enumerable g) (he : Primrec e) (hd : Primrec d) (hn : Primrec n)
    (hs : Primrec s) (hY : Primrec Y) :
    REPred (fun x => Check g (e x) (d x) (n x) (s x) (Y x)) := by
  apply enum_exists
  apply enum_exists
  apply enum_exists
  have hx := Primrec.fst (α := (α × ℕ) × ℕ) (β := ℕ)
  have hy := Primrec.fst.comp hx
  have hz := Primrec.fst.comp hy
  have hT := Primrec.snd.comp hy
  have hu := Primrec.snd.comp hx
  have hh (k : Fin 2) := (sample_known hT hu .snd (hn.comp hz) k).eq_re
    (row_known (hY.comp hz) (hn.comp hz) (hs.comp hz) k)
  exact both (data_re hg (he.comp hz) (hd.comp hz) (hn.comp hz) (hs.comp hz) hT hu .snd)
    (both (hh 0) (hh 1))

theorem graph_re (hg : Isolates.Enumerable g) : Isolates.Enumerable (graph g) := by
  unfold Isolates.Enumerable graph
  apply enum_exists
  have hx := Primrec.fst (α := ℕ × ℕ × ℕ × Coeff) (β := ℕ)
  have hp := Primrec.unpair.comp (Primrec.fst.comp hx)
  have hi := Primrec.snd.comp hx
  have hj := Primrec.snd.comp hi
  have hn := Primrec.nat_add.comp (Primrec.fst.comp hi) (Primrec.fst.comp hj)
  have ht := at_pr.comp (Primrec.snd.pair (hn.pair (Primrec.fst.comp hj)))
  apply both (Primrec.eq.comp ht (Primrec.snd.comp hj)).computablePred.to_re
  apply enum_all (Primrec.succ.comp hn)
  exact check_re hg (Primrec.fst.comp (hp.comp .fst)) (Primrec.snd.comp (hp.comp .fst))
    (hn.comp .fst) .snd (Primrec.snd.comp .fst)

end

variable {A B : Jet} {F : Pt → Pt} {ψ : ℝ → ℝ}

section
variable {e d : ℕ}

theorem check_iff (he : Coefficients machine e A) (hf : Expansion A F)
    (h : Implicit g d ψ) (hb : Expansion B (sheared F ψ)) (n s Y : ℕ) :
    Check g e d n s Y ↔ ∀ k, row Y n s k = rowSum B n s k := by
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
    (h : Implicit g d ψ) (hb : Expansion B (sheared F ψ)) (i j : ℕ) (k : Fin 2) :
    IsAlgebraic ℚ (B (i,j) k) := by
  let n := i+j
  have hs (s : ℕ) : IsAlgebraic ℚ (rowSum B n s k) := by
    obtain ⟨T,u,w,ht⟩ := data_exists he h n s
    obtain ⟨f,_,hv⟩ := sample_known (α := ℕ) (.const T) (.const u) (.const w) (.const n) k
    exact (algebraic_range _).mp ⟨f 0,(hv 0).trans (ht.correct he hf h hb k)⟩
  simpa [n] using Chain.interpolate n (fun l => B (n-l,l) k) hs j (by unfold n; omega)

theorem graph_coeff (he : Coefficients machine e A) (hf : Expansion A F)
    (h : Implicit g d ψ) (hb : Expansion B (sheared F ψ)) :
    Coefficients (graph g) (Nat.pair e d) B := by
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

end

end Plane.Foliate.TaylorShear
