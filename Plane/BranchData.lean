import Plane.BranchTest
import Plane.BranchUnit
import Plane.BranchRelationSeries

/-! # Finite data of the restricted Taylor series -/
noncomputable section
namespace Plane.Branch
open Chain Euler.Net Filter Topology PowerSeries
open Isolates.Level (read)

variable {e a m : ℕ} {A B : Poly} {v : ℕ → Pt → ℝ} {P : Pt → ℝ} {ψ : ℝ → ℝ}

theorem Chart.hit (h : Chart e A a v P ψ) (B : Poly) (n b : ℕ) :
    Hit e A B a n b ↔ coeff n (jet (restrict v ψ B)) = read b := by
  obtain ⟨J,he,hf,hn⟩ := h.data B
  exact coeff_iff he hf h.curve h.origin h.solves hn n b

theorem Chart.obtain_hit (h : Chart e A a v P ψ) (B : Poly) (n : ℕ) :
    ∃ b, Hit e A B a n b := by
  obtain ⟨J,he,hf,hn⟩ := h.data B
  exact coeff_exists he hf h.curve h.origin h.solves hn n

theorem Chart.table_iff (h : Chart e A a v P ψ) {C : List Poly} {T : ℕ} :
    Table e A a m C T ↔ ∀ i ≤ m, ∀ j ≤ m*a,
      coeff j (jet (restrict v ψ (coeffPoly C m i))) = read (Isolates.atIndex T i j).1 := by
  simp only [Table,h.hit,Nat.lt_succ_iff]

theorem Chart.obtain_table (h : Chart e A a v P ψ) (C : List Poly) (m : ℕ) :
    ∃ T, Table e A a m C T := by
  choose w hw using (fun i j => h.obtain_hit (coeffPoly C m i) j)
  let n := max m (m*a)
  let L : List Isolates.Coeff := List.ofFn fun p : Fin ((n+1)^2) =>
    (w p.val.unpair.1 p.val.unpair.2,0)
  refine ⟨Encodable.encode L,fun i hi j hj => ?_⟩
  have ht : Nat.pair i j < (n+1)^2 := (Nat.pair_lt_max_add_one_sq i j).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le_max (by omega) (by omega))) _)
  simpa only [Isolates.atIndex,Isolates.row,L,Encodable.encodek,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left ht,Option.getD_some,Nat.unpair_pair] using hw i j


theorem Chart.lead (h : Chart e A a v P ψ) {b : ℕ} (hl : Lead e A a b) :
    constantCoeff (unitSeries P ψ) = read b := by
  obtain ⟨x,y,hx,hy,he⟩ := hl
  have hj := congrArg (coeff a) h.power
  rw [jet_sub (restrict_analytic h.system h.curve h.origin _)
    (restrict_analytic h.system h.curve h.origin _),map_sub,(h.hit _ _ _).mp hx,
    (h.hit _ _ _).mp hy,he] at hj
  rw [hj]
  simpa only [coeff_zero_eq_constantCoeff,zero_add] using (coeff_X_pow_mul (unitSeries P ψ) a 0).symm

theorem Chart.obtain_lead (h : Chart e A a v P ψ) : ∃ b, Lead e A a b := by
  obtain ⟨x,hx⟩ := h.obtain_hit (diff (along e 1) A) a
  obtain ⟨y,hy⟩ := h.obtain_hit (diff (along e 0) A) a
  obtain ⟨b,hb⟩ := (Focal.Exact.algebraic_range _).mpr
    ((Isolates.Level.Project.read_alg x).sub (Isolates.Level.Project.read_alg y))
  exact ⟨b,x,y,hx,hy,hb.symm⟩

theorem Chart.reject (h : Chart e A a v P ψ) (B : Poly) :
    Reject e A B a ↔ jet (restrict v ψ B) ≠ 0 := by
  constructor
  · rintro ⟨n,x,hx,hn⟩ he
    have hh := (h.hit _ _ _).mp hx
    rw [he,map_zero] at hh
    exact hn hh.symm
  intro hn
  by_contra! hb
  apply hn
  apply PowerSeries.ext
  intro n
  obtain ⟨x,hx⟩ := h.obtain_hit B n
  rw [(h.hit _ _ _).mp hx,map_zero]
  exact by_contra fun he => hb ⟨n,x,hx,he⟩

end Plane.Branch
