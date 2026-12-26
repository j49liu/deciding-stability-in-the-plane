import Plane.MarkAttraction
import Plane.PoleDecidePointRE
import Plane.ProjectTable

/-!
# Compiling finite polynomial fields into finite chains

Two generators give the Cartesian coordinates. The remaining letters
denote real algebraic constants. A zero word records the original input
index so that distinct tables yield distinct chain programs.
-/
noncomputable section
namespace Plane.Chain.Table
open Euler.Net Filter Topology
open Escape (coords)
open Evolution.PolynomialChart (raw raw_zero)
open Focal.Exact (Known algebraicNames)
open Isolates.Level (read)

private def gather (n : ℕ) (p : ℕ → Poly) : Poly := (List.range n).flatMap p

private theorem gather_value (n : ℕ) (p : ℕ → Poly) (v : ℕ → ℝ) :
    value v (gather n p) = ∑ i ∈ Finset.range n, value v (p i) := by
  induction n with
  | zero => simp [gather,value]
  | succ n ih =>
    simp only [gather,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,value_append,Finset.sum_range_succ]
    rw [← ih]; rfl

private theorem gather_comp {α : Type} [Primcodable α] {n : α → ℕ} (hn : Computable n)
    {p : α → ℕ → Poly} (hp : Computable (fun a : α × ℕ => p a.1 a.2)) :
    Computable (fun a => gather (n a) (p a)) := by
  apply (Computable.nat_rec (h := fun a t => t.2 ++ p a t.1) hn (.const [])
    (Primrec.list_append.to_comp.comp (Computable.snd.comp .snd)
      (hp.comp (Computable.fst.pair (Computable.fst.comp .snd))))).of_eq
  intro a
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gather,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil]
    rw [ih]; rfl

private def mono (n i b : ℕ) : Poly :=
  [List.replicate i 0 ++ List.replicate (n-i) 1 ++ [b+2]]

private theorem letters_pr (b : ℕ) : Primrec (fun n => List.replicate n b) := by
  apply (Primrec.list_map (g := fun _ _ => b) Primrec.list_range
    (Primrec.const b).to₂).of_eq
  intro n
  rw [List.map_const',List.length_range]

private theorem mono_pr :
    Primrec (fun p : ℕ × ℕ × ℕ => mono p.1 p.2.1 p.2.2) := by
  have hi := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
  have hb := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
  exact Primrec.list_cons.comp (Primrec.list_append.comp
    (Primrec.list_append.comp ((letters_pr 0).comp hi)
      ((letters_pr 1).comp (Primrec.nat_sub.comp .fst hi)))
    (Primrec.list_cons.comp (Primrec.nat_add.comp hb (.const 2)) (.const []))) (.const [])

private def component (d : ℕ) (c : ℕ → ℕ → ℕ) :=
  gather d fun j => gather (1+j+1) fun i => mono (1+j) i (c (1+j) i)

private theorem component_comp {d : ℕ → ℕ} (hd : Computable d) {c : ℕ → ℕ → ℕ → ℕ}
    (hc : Computable (fun p : ℕ × ℕ × ℕ => c p.1 p.2.1 p.2.2)) :
    Computable (fun e => component (d e) (c e)) := by
  have hj : Computable (fun p : ℕ × ℕ => 1+p.2) :=
    Primrec.nat_add.to_comp.comp (.const 1) .snd
  have hu := hj.comp (Computable.fst (α := ℕ × ℕ) (β := ℕ))
  have hh := mono_pr.to_comp.comp (hu.pair (Computable.snd.pair
    (hc.comp ((Computable.fst.comp .fst).pair (hu.pair .snd)))))
  have hb := gather_comp (p := fun a i => mono (1+a.2) i (c a.1 (1+a.2) i))
    (Primrec.nat_add.to_comp.comp hj (.const 1)) hh
  exact gather_comp (p := fun e j => gather (1+j+1) fun i => mono (1+j) i (c e (1+j) i)) hd hb

private def blank := Encodable.encode (([],[],[]) : Data)
private def generators := pullGenerators (fun i _ => read i) false 0

private theorem coordinate_system : System (pull blank false 0) generators := by
  have hr (i : ℕ) : row blank i = (i,[],[]) := by
    simp [blank,row,get,List.getD_eq_getElem?_getD]
  have hv : System blank (fun i _ => read i) := by
    refine ⟨fun _ => analyticAt_const,fun i => by rw [initial,hr],fun i => ?_⟩
    filter_upwards with z
    intro w
    simp [hr,value]
  exact hv.pull false 0

private theorem component_value {c : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℂ} (k : Fin 2)
    (hc : ∀ j i, read (c j i) = coords (C j i) k) (d : ℕ) (z : Pt) :
    value (fun i => generators i z) (component d c) = pointField (raw d C) z k := by
  simp only [component,gather_value,pointField,raw,Euler.Disk.shift_sum,
    Evolution.PolynomialChart.forms,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp [mono,value,word,List.prod_replicate,generators,pullGenerators,hc,mul_assoc]


private def zeroName := (algebraicNames.rat 0).choose

private def program (e : ℕ) (p q : Poly) :=
  Branch.repack (pull blank false 0) q ([e,zeroName+2] :: p)

private theorem program_comp {p q : ℕ → Poly} (hp : Computable p) (hq : Computable q) :
    Computable (fun e => program e (p e) (q e)) :=
  Primrec.encode.to_comp.comp ((Computable.const (get (pull blank false 0)).1).pair
    ((Primrec.list_cons.to_comp.comp (Primrec.list_cons.to_comp.comp .id (.const [zeroName+2]))
      hp).pair hq))

private theorem program_injective (p q : ℕ → Poly) :
    Function.Injective (fun e => program e (p e) (q e)) := by
  intro e f he
  have h := congrArg (fun n => (get n).2.1) he
  simp only [program,Branch.repack_get,List.cons.injEq] at h
  exact h.1.1

private theorem program_input {C : ℕ → ℕ → ℂ} (d e : ℕ) {c b : ℕ → ℕ → ℕ}
    (hc : ∀ j i, read (c j i) = coords (C j i) 0)
    (hb : ∀ j i, read (b j i) = coords (C j i) 1) :
    Input (program e (component d c) (component d b)) (raw d C) := by
  have hs : System (program e (component d c) (component d b)) generators := by
    refine ⟨coordinate_system.analytic,fun i => ?_,fun i => ?_⟩
    · simp only [initial,row,program,Branch.repack_get]
      exact coordinate_system.init i
    simp only [row,program,Branch.repack_get]
    exact coordinate_system.equation i
  refine ⟨⟨generators,hs,Eventually.of_forall fun z k => ?_⟩,raw_zero d C⟩
  have hz : generators (zeroName+2) z = 0 := by
    change read zeroName = 0
    simpa [Isolates.Level.read,zeroName] using (algebraicNames.rat 0).choose_spec
  fin_cases k
  · simpa [program,field,word_cons,value_cons,hz] using (component_value 0 hc d z).symm
  · simpa [program,field] using (component_value 1 hb d z).symm

theorem compiler {d : ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℂ} (hd : Computable d)
    (hc : ∀ k, algebraicNames.Known
      (fun p : ℕ × ℕ × ℕ => coords (C p.1 p.2.1 p.2.2) k)) :
    ∃ code : ℕ → ℕ, Computable code ∧ Function.Injective code ∧
      ∀ e, Input (code e) (raw (d e) (C e)) := by
  obtain ⟨c,cc,hc'⟩ := hc 0
  obtain ⟨b,cb,hb'⟩ := hc 1
  refine ⟨_,program_comp
    (component_comp (c := fun e j i => c (e,j,i)) hd cc)
    (component_comp (c := fun e j i => b (e,j,i)) hd cb),program_injective _ _,fun e => ?_⟩
  exact program_input _ _ (fun j i => hc' (e,j,i)) (fun j i => hb' (e,j,i))

end Plane.Chain.Table

namespace Plane.AlgebraicSeries
open Chain Escape
open Focal.Exact (Known algebraicNames)

theorem table_chain (d : ℕ) :
    ∃ code : ℕ → ℕ, Computable code ∧ Function.Injective code ∧
      ∀ e, Input (code e) (tableField d e) := by
  apply Chain.Table.compiler (C := polynomialTable) (d := fun _ => d) (.const d)
  intro k
  simp only [polynomialTable,coords.apply_symm_apply]
  fin_cases k
  · exact Known.code _ (Primrec.fst.comp Isolates.at_pr)
  · exact Known.code _ (Primrec.snd.comp Isolates.at_pr)

end Plane.AlgebraicSeries

namespace Plane.Evolution.PolynomialChart.Rational
open Chain

theorem polynomial_chain :
    ∃ code : ℕ → ℕ, Computable code ∧ Function.Injective code ∧
      ∀ e, Input (code e) (polynomial e) := by
  apply Chain.Table.compiler (d := degree) (C := coeff) codes.degree_pr.to_comp
  intro k
  fin_cases k
  · exact coeff_known .fst (Primrec.fst.comp .snd) (Primrec.snd.comp .snd) 0
  · exact coeff_known .fst (Primrec.fst.comp .snd) (Primrec.snd.comp .snd) 1

end Plane.Evolution.PolynomialChart.Rational
