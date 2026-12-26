import Plane.FocalSample
import Plane.MeshRE

/-! # Effective exact arithmetic for the focal test

The representation need not be injective. Real names need only support
addition, multiplication, zero tests and strict sign tests. The literals
include the rationals. No root isolation or division algorithm is needed.
-/
noncomputable section
namespace Plane.Focal
open Finset

structure Exact where
  val : ℕ → ℝ
  rat : ∀ q : ℚ, ∃ k, val k = q
  add : ℕ → ℕ → ℕ
  mul : ℕ → ℕ → ℕ
  add_comp : Computable₂ add
  mul_comp : Computable₂ mul
  add_spec : ∀ i j, val (add i j) = val i + val j
  mul_spec : ∀ i j, val (mul i j) = val i * val j
  eq_re : REPred (fun p : ℕ × ℕ => val p.1 = val p.2)
  neg_re : REPred (fun n => val n < 0)
  pos_re : REPred (fun n => 0 < val n)

namespace Exact
variable (D : Exact)

def algebra : Subalgebra ℚ (Unit → ℝ) where
  carrier := {f | ∃ k, D.val k = f ()}
  algebraMap_mem' q := D.rat q
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨j,hj⟩
    exact ⟨D.add k j,by rw [D.add_spec,hk,hj];rfl⟩
  mul_mem' := by
    rintro x y ⟨k,hk⟩ ⟨j,hj⟩
    exact ⟨D.mul k j,by rw [D.mul_spec,hk,hj];rfl⟩
  one_mem' := by simpa using D.rat 1
  zero_mem' := by simpa using D.rat 0

theorem named (n : ℕ) : (fun _ : Unit => D.val n) ∈ D.algebra := ⟨n,rfl⟩

variable {β γ : Type} [Primcodable β] [Primcodable γ]

def Known (u : β → ℝ) := ∃ g : β → ℕ, Computable g ∧ ∀ i, D.val (g i) = u i

namespace Known
variable {D} {u v : β → ℝ}

theorem code (D : Exact) {g : β → ℕ} (hg : Primrec g) :
    D.Known (fun i => D.val (g i)) := ⟨g,hg.to_comp,fun _ => rfl⟩

theorem zero (D : Exact) : D.Known (fun _ : β => 0) := by
  obtain ⟨n,hn⟩ := D.rat 0
  exact ⟨fun _ => n,.const _,fun _ => by simpa using hn⟩

theorem one (D : Exact) : D.Known (fun _ : β => 1) := by
  obtain ⟨n,hn⟩ := D.rat 1
  exact ⟨fun _ => n,.const _,fun _ => by simpa using hn⟩

theorem add (hu : D.Known u) (hv : D.Known v) :
    D.Known (fun i => u i + v i) := by
  obtain ⟨g,hg,he⟩ := hu
  obtain ⟨f,hf,hd⟩ := hv
  exact ⟨_,D.add_comp.comp hg hf,fun i => by rw [D.add_spec,he,hd]⟩

theorem mul (hu : D.Known u) (hv : D.Known v) :
    D.Known (fun i => u i * v i) := by
  obtain ⟨g,hg,he⟩ := hu
  obtain ⟨f,hf,hd⟩ := hv
  exact ⟨_,D.mul_comp.comp hg hf,fun i => by rw [D.mul_spec,he,hd]⟩

theorem ite {p : β → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (hu : D.Known u) (hv : D.Known v) :
    D.Known (fun i => if p i then u i else v i) := by
  obtain ⟨g,hg,he⟩ := hu
  obtain ⟨f,hf,hd⟩ := hv
  refine ⟨_,Computable.cond hp.decide.to_comp hg hf,fun i => ?_⟩
  by_cases hi : p i <;> simp [hi,he,hd]

theorem sum {N : β → ℕ} {f : β → ℕ → ℝ} (hN : Primrec N)
    (hf : D.Known (fun x : β × ℕ => f x.1 x.2)) :
    D.Known (fun i => ∑ k ∈ range (N i), f i k) := by
  obtain ⟨g,hg,he⟩ := hf
  obtain ⟨z,hz⟩ := D.rat 0
  refine ⟨_,Computable.nat_rec (h := fun i p => D.add p.2 (g (i,p.1)))
    hN.to_comp (.const z) (D.add_comp.comp (Computable.snd.comp .snd)
      (hg.comp (Computable.fst.pair (Computable.fst.comp .snd)))),fun i => ?_⟩
  dsimp only
  generalize N i = n
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    simp only [D.add_spec,he,ih,sum_range_succ]

theorem nat (D : Exact) {N : β → ℕ} (hN : Primrec N) :
    D.Known (fun i => (N i : ℝ)) := by
  simpa using (sum (f := fun _ _ => 1) hN (one D))

theorem pow {N : β → ℕ} (hu : D.Known u) (hN : Primrec N) :
    D.Known (fun i => u i ^ N i) := by
  obtain ⟨g,hg,he⟩ := hu
  obtain ⟨z,hz⟩ := D.rat 1
  refine ⟨_,Computable.nat_rec (h := fun i p => D.mul p.2 (g i))
    hN.to_comp (.const z) (D.mul_comp.comp (Computable.snd.comp .snd)
      (hg.comp .fst)),fun i => ?_⟩
  dsimp only
  generalize N i = n
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    simp only [D.mul_spec,he,ih,pow_succ]

theorem list (d : γ) {w : β → List γ} {f : β → γ → ℝ} (hw : Primrec w)
    (hf : D.Known (fun x : β × γ => f x.1 x.2)) :
    D.Known (fun i => ((w i).map (f i)).sum) := by
  obtain ⟨g,hg,he⟩ := hf
  have hh := sum (D := D) (f := fun i j => f i ((w i).getD j d))
    (Primrec.list_length.comp hw) ⟨_,hg.comp
      (Primrec.fst.pair ((Primrec.list_getD d).comp (hw.comp .fst) .snd)).to_comp,
      fun x => he _⟩
  convert hh using 1
  funext i
  conv_lhs => rw [← List.ofFn_getElem (xs := w i),List.map_ofFn,List.sum_ofFn]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp [List.getD_eq_getElem?_getD,j.isLt]

theorem eq_re (hu : D.Known u) (hv : D.Known v) : REPred (fun i => u i = v i) := by
  obtain ⟨g,hg,he⟩ := hu
  obtain ⟨f,hf,hd⟩ := hv
  apply (show REPred (fun i => D.val (g i) = D.val (f i)) from
    Partrec.comp D.eq_re (hg.pair hf)).of_eq
  simp only [he,hd,implies_true]

end Known
end Exact
end Plane.Focal
