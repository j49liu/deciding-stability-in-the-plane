import Plane.PolynomialMonodromy
import Plane.PoleRaysBound
import Plane.IsolateEffective
import Plane.ProbeCoords

/-! # Local isolation for finite algebraic polynomial tables -/

noncomputable section
namespace Plane.AlgebraicSeries
open Euler Finset
open Escape (coords)
open Evolution.PolynomialChart
open Focal.Exact (algebraicNames Known)
open Isolates.Level (Side Code axis squares run Degree)

namespace TableSector

/-- The polynomial field discards the degree-zero row of the input. -/
def slot (z e n : ℕ) : Isolates.Coeff :=
  if n.unpair.1 = 0 then (z,z) else Isolates.atIndex e n.unpair.1 n.unpair.2

def pad (z d e : ℕ) :=
  Encodable.encode ((List.range ((d+1)^2)).map (slot z e))

lemma pad_pr (z d : ℕ) : Primrec (pad z d) := by
  have hu := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hs : Primrec₂ (slot z) := (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp hu) (.const 0))
    (.const (z,z)) (Isolates.at_pr.comp (.pair .fst hu))).to₂
  exact Primrec.encode.comp (Primrec.list_map (.const (List.range ((d+1)^2))) hs)

variable {z : ℕ}

lemma read_entry (hz : algebraicNames.val z = 0) (d e : ℕ) (l : Fin 2)
    {k i : ℕ} (hk : k ≤ d) (hi : i ≤ k) :
    Isolates.Level.read (Isolates.Level.entry (Isolates.atIndex (pad z d e) k i) l) =
      if k = 0 then 0 else vector (Isolates.atIndex e k i) l := by
  have h : Nat.pair k i < (d+1)^2 := (Nat.pair_lt_max_add_one_sq k i).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hk (hi.trans hk))) 2)
  have he : Isolates.atIndex (pad z d e) k i = slot z e (Nat.pair k i) := by
    simp [Isolates.atIndex,Isolates.row,pad,List.getD_eq_getElem?_getD,h]
  rw [he]
  by_cases hk0 : k = 0 <;> fin_cases l <;>
    simp [slot,Nat.unpair_pair,hk0,Isolates.Level.entry,Isolates.Level.read,hz,vector]

lemma component_eq (hz : algebraicNames.val z = 0) (d e : ℕ) (s : Side) (l : Fin 2) (t u : ℝ) :
    Isolates.Level.component Isolates.Level.read s d (pad z d e) l t u =
      coords (tableField d e (coords.symm (axis s t u))) l := by
  rw [Isolates.Level.component,sum_range_succ',sum_range_one,read_entry hz d e l
    (Nat.zero_le _) le_rfl]
  simp only [ite_true,mul_zero,add_zero]
  rw [tableField,raw,Disk.shift_sum,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro k hk
  rw [forms,add_comm 1 k,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro i hi
  rw [read_entry hz d e l (mem_range.mp hk) (Nat.le_of_lt_succ (mem_range.mp hi)),
    ite_eq_right (Nat.succ_ne_zero k),map_smul,Pi.smul_apply,smul_eq_mul,polynomialTable,
    coords.apply_symm_apply]
  rfl

def value (d e : ℕ) (s : Side) (t u : ℝ) :=
  ‖tableField d e (coords.symm (axis s t u))‖^2

lemma value_eq (hz : algebraicNames.val z = 0) (d e : ℕ) (s : Side) :
    value d e s = squares s d (pad z d e) := by
  funext t u
  rw [value,Complex.sq_norm,Complex.normSq_apply,squares,
    component_eq hz,component_eq hz]
  simp [sq]

lemma exists_code (d e : ℕ) (s : Side) : ∃ p : Code, run p = value d e s := by
  obtain ⟨z,hz⟩ := algebraicNames.rat 0
  rw [Rat.cast_zero] at hz
  obtain ⟨P,hP⟩ := Isolates.Level.squares_bi s d (pad z d e)
  obtain ⟨p,hp⟩ := Isolates.Level.onto P
  exact ⟨p,funext fun t => funext fun u => by rw [run,hp,hP,value_eq hz]⟩

lemma code_iff (d e : ℕ) (s : Side) (p : Code) :
    run p = value d e s ↔
      ∀ i < 4*d+Isolates.Level.weight p+1,
        ∀ j < 4*d+Isolates.Level.weight p+1, run p i j = value d e s i j := by
  obtain ⟨z,hz⟩ := algebraicNames.rat 0
  rw [Rat.cast_zero] at hz
  rw [value_eq hz]
  exact ⟨fun h _ _ _ _ => by rw [h],fun h => funext fun t => funext fun u =>
    ((Degree.code p).weaken (Nat.le_add_left _ _)).equal
      ((Isolates.Level.squares_degree s d (pad z d e)).weaken (Nat.le_add_right _ _)) h t u⟩

lemma code_re (d : ℕ) (s : Side) :
    REPred (fun a : ℕ × Code => run a.2 = value d a.1 s) := by
  obtain ⟨z,hz⟩ := algebraicNames.rat 0
  rw [Rat.cast_zero] at hz
  simp only [code_iff]
  simp only [value_eq hz]
  have hn : Primrec (fun a : ℕ × Code => 4*d+Isolates.Level.weight a.2+1) :=
    Primrec.succ.comp (Primrec.nat_add.comp (.const (4*d)) (Isolates.Level.weight_pr.comp .snd))
  apply enum_all hn
  apply enum_all (hn.comp .fst)
  have ha := Primrec.fst.comp (Primrec.fst (α := (ℕ × Code) × ℕ) (β := ℕ))
  have hi := Known.nat algebraicNames (Primrec.snd.comp (Primrec.fst (α := (ℕ × Code) × ℕ) (β := ℕ)))
  have hj := Known.nat algebraicNames (Primrec.snd (α := (ℕ × Code) × ℕ) (β := ℕ))
  exact (Isolates.Level.run_known (Primrec.snd.comp ha) hi hj).eq_re
    (Isolates.Level.squares_known s (.const d) ((pad_pr z d).comp (Primrec.fst.comp ha)) hi hj)


lemma lift_re {P : (ℝ → ℝ → ℝ) → Prop}
    (hp : REPred (fun p : Code => P (run p))) (d : ℕ) (s : Side) :
    REPred (fun e => P (value d e s)) := by
  have ht := both (code_re d s) (Euler.pre hp (Primrec.snd (α := ℕ)))
  apply (enum_exists (P := fun e p => run p = value d e s ∧ P (run p)) ht).of_eq
  intro e
  constructor
  · rintro ⟨p,he,hp⟩
    rwa [← he]
  · intro h
    obtain ⟨p,he⟩ := exists_code d e s
    exact ⟨p,he,by rwa [he]⟩

lemma lift_decision {P : (ℝ → ℝ → ℝ) → Prop}
    (hp : ComputablePred (fun p : Code => P (run p))) (d : ℕ) (s : Side) :
    ComputablePred (fun e => P (value d e s)) :=
  ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨lift_re (P := P) hp.to_re d s,lift_re (P := fun f => ¬P f) hp.not.to_re d s⟩

lemma conjunction {P Q : ℕ → Prop} (hp : ComputablePred P) (hq : ComputablePred Q) :
    ComputablePred (fun e => P e ∧ Q e) := by
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨both hp.to_re hq.to_re,?_⟩
  apply (either hp.not.to_re hq.not.to_re).of_eq
  intro e
  tauto

def ZeroFree (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r → ∀ u ∈ Isolates.Level.unit, f t u ≠ 0

lemma isolated_iff (d e : ℕ) :
    Cycle.Isolated (tableField d e) ↔ ∀ s : Side, ZeroFree (value d e s) := by
  constructor
  · rintro ⟨r,hr,h⟩ s
    refine ⟨r/2,half_pos hr,fun t ht htr u hu => ?_⟩
    have ha := Isolates.Level.axis_norm s ht hu
    have hn := (map_ne_zero_iff coords.symm coords.symm.injective).mpr
      (norm_pos_iff.mp (ht.trans_eq ha.symm))
    apply pow_ne_zero 2
    apply norm_ne_zero_iff.mpr
    apply h _ hn
    apply (Net.norm_uncoords _).trans_lt
    rw [ha]
    linarith
  · intro h
    unfold ZeroFree at h
    choose r hr hh using h
    obtain ⟨s,_,hs⟩ := exists_min_image univ r univ_nonempty
    refine ⟨r s,hr s,fun z hz hzr he => ?_⟩
    have hv := norm_pos_iff.mpr ((map_ne_zero_iff coords coords.injective).mpr hz)
    obtain ⟨a,u,hu,ha⟩ := Isolates.Level.axis_covers hv
    have ht := (Net.norm_coords z).trans_lt (hzr.trans_le (hs a (mem_univ a)))
    exact hh a _ hv ht u hu (by simp [value,ha,he])

end TableSector

open TableSector in
theorem table_isolation_of_sections (d : ℕ)
    (h : ComputablePred (fun p : Code => ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      ∀ u ∈ Isolates.Level.unit, run p t u ≠ 0)) :
    ComputablePred (fun e => Cycle.Isolated (tableField d e)) := by
  have ht := lift_decision (P := ZeroFree) h d
  apply (conjunction (ht (false,false)) (conjunction (ht (false,true))
    (conjunction (ht (true,false)) (ht (true,true))))).of_eq
  intro e
  rw [isolated_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩ ⟨_|_,_|_⟩ <;> assumption
  · exact fun h => ⟨h _,h _,h _,h _⟩

end Plane.AlgebraicSeries
