import Plane.PoleDecidePoint
import Plane.IsolateEffective
import Plane.ProbeCoords

/-!
# Restricting a rational polynomial field to square sectors

The table of the original field has no constant term. Its conversion
to algebraic names therefore sets the degree-zero row to zero even
if the input code stores a different value there.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational
open Scalar.Numeric Euler Finset
open Escape (coords)
open Focal.Exact (algebraicNames Known)
open Isolates.Level (Side axis dir Code Degree)

def sectionValue (e : ℕ) (s : Side) (t u : ℝ) :=
  ‖polynomial e (coords.symm (axis s t u))‖^2

def slot (e n : ℕ) : Isolates.Coeff :=
  let v := if n.unpair.1 = 0 then blank else (read e).2.getD n blank
  (rationalName v.1,rationalName v.2)

def sectionTable (e : ℕ) :=
  Encodable.encode ((List.range ((degree e+1)^2)).map (slot e))

theorem slot_pr : Primrec₂ slot := by
  have hn := Primrec.snd (α := ℕ) (β := ℕ)
  have ht := (Primrec.list_getD blank).comp (Primrec.snd.comp (read_pr.comp .fst)) hn
  have hv := Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp hn)) (.const 0))
    (.const blank) ht
  exact ((rationalName_pr.comp (Primrec.fst.comp hv)).pair
    (rationalName_pr.comp (Primrec.snd.comp hv))).to₂

theorem sectionTable_pr : Primrec sectionTable := by
  have hs := Primrec.succ.comp codes.degree_pr
  have hn : Primrec (fun e => (degree e+1)^2) := by
    simp only [sq]
    exact Primrec.nat_mul.comp hs hs
  exact Primrec.encode.comp (Primrec.list_map (Primrec.list_range.comp hn) slot_pr)

theorem table_entry (e : ℕ) {k i : ℕ} (hk : k ≤ degree e) (hi : i ≤ k) :
    Isolates.atIndex (sectionTable e) k i = slot e (Nat.pair k i) := by
  have h : Nat.pair k i < (degree e+1)^2 := (Nat.pair_lt_max_add_one_sq k i).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hk (hi.trans hk))) 2)
  simp [Isolates.atIndex,Isolates.row,sectionTable,List.getD_eq_getElem?_getD,h]

theorem section_entry (e : ℕ) (l : Fin 2) {k i : ℕ} (hk : k ≤ degree e) (hi : i ≤ k) :
    Isolates.Level.read (Isolates.Level.entry (Isolates.atIndex (sectionTable e) k i) l) =
      if k = 0 then 0 else Disk.vec (coeff e k i) l := by
  rw [table_entry e hk hi,coeff_spec]
  by_cases hz : k = 0
  · fin_cases l <;> simp [slot,Nat.unpair_pair,hz,blank,Isolates.Level.entry,Isolates.Level.read]
  · fin_cases l <;> simp [slot,Nat.unpair_pair,hz,Isolates.Level.entry,Isolates.Level.read,Disk.vec]

theorem section_component (e : ℕ) (s : Side) (l : Fin 2) (t u : ℝ) :
    Isolates.Level.component Isolates.Level.read s (degree e) (sectionTable e) l t u =
      Disk.vec (polynomial e (coords.symm (axis s t u))) l := by
  rw [Isolates.Level.component,sum_range_succ',sum_range_one,section_entry e l (Nat.zero_le _) le_rfl]
  simp only [ite_true,mul_zero,add_zero]
  rw [polynomial,raw,Disk.shift_sum]
  have hr (z : ℂ) (k : ℕ) : Disk.vec (forms (coeff e) k z) l =
      ∑ i ∈ range (k+1), z.re^i * z.im^(k-i) * Disk.vec (coeff e k i) l := by
    fin_cases l <;> simp only [forms,Fin.zero_eta,Fin.mk_one,Disk.vec_zero,Disk.vec_one,
      Complex.re_sum,Complex.im_sum,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  have hv (f : ℕ → ℂ) (d : ℕ) :
      Disk.vec (∑ i ∈ range d, f i) l = ∑ i ∈ range d, Disk.vec (f i) l := by
    fin_cases l <;> simp only [Fin.zero_eta,Fin.mk_one,Disk.vec_zero,Disk.vec_one,
      Complex.re_sum,Complex.im_sum]
  rw [hv]
  apply sum_congr rfl
  intro k hk
  rw [hr,add_comm 1 k]
  apply sum_congr rfl
  intro i hi
  rw [section_entry e l (mem_range.mp hk) (Nat.le_of_lt_succ (mem_range.mp hi)),
    ite_eq_right (Nat.succ_ne_zero k)]
  rfl

theorem section_eq (e : ℕ) (s : Side) :
    sectionValue e s = Isolates.Level.squares s (degree e) (sectionTable e) := by
  funext t u
  rw [sectionValue,Complex.sq_norm,Complex.normSq_apply,Isolates.Level.squares,
    section_component,section_component]
  simp [sq]


theorem exists_sectionCode (e : ℕ) (s : Side) :
    ∃ p : Code, ∀ t u, Isolates.Level.run p t u = sectionValue e s t u := by
  obtain ⟨P,hP⟩ := Isolates.Level.squares_bi s (degree e) (sectionTable e)
  obtain ⟨p,hp⟩ := Isolates.Level.onto P
  exact ⟨p,fun t u => by rw [Isolates.Level.run,hp,hP,section_eq]⟩

theorem section_degree (e : ℕ) (s : Side) :
    Degree (4*degree e) (sectionValue e s) := by
  rw [section_eq]
  exact Isolates.Level.squares_degree s (degree e) (sectionTable e)

theorem sectionCode_iff (e : ℕ) (s : Side) (p : Code) :
    (∀ t u, Isolates.Level.run p t u = sectionValue e s t u) ↔
      ∀ i < 4*degree e+Isolates.Level.weight p+1,
        ∀ j < 4*degree e+Isolates.Level.weight p+1, Isolates.Level.run p i j = sectionValue e s i j := by
  exact ⟨fun h i _ j _ => h i j,
    ((Degree.code p).weaken (Nat.le_add_left _ _)).equal
      ((section_degree e s).weaken (Nat.le_add_right _ _))⟩

theorem sectionCode_re (s : Side) :
    REPred (fun a : ℕ × Code => ∀ t u, Isolates.Level.run a.2 t u = sectionValue a.1 s t u) := by
  simp only [sectionCode_iff]
  simp only [section_eq]
  have hd := codes.degree_pr.comp (Primrec.fst (α := ℕ) (β := Code))
  have hn := Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) hd)
    (Isolates.Level.weight_pr.comp .snd))
  apply enum_all hn
  apply enum_all (hn.comp .fst)
  have hz := Primrec.fst.comp (Primrec.fst (α := (ℕ × Code) × ℕ) (β := ℕ))
  have hi := Known.nat algebraicNames (Primrec.snd.comp (Primrec.fst (α := (ℕ × Code) × ℕ) (β := ℕ)))
  have hj := Known.nat algebraicNames (Primrec.snd (α := (ℕ × Code) × ℕ) (β := ℕ))
  exact (Isolates.Level.run_known (Primrec.snd.comp hz) hi hj).eq_re
    (Isolates.Level.squares_known s (hd.comp hz) (sectionTable_pr.comp (Primrec.fst.comp hz)) hi hj)

theorem unique_iff_sections (e : ℕ) :
    Unique (degree e) (coeff e) ↔
      ∀ s : Side, ∀ t : ℝ, t ≠ 0 → ∀ u ∈ Isolates.Level.unit, sectionValue e s t u ≠ 0 := by
  constructor
  · intro h s t ht u _
    have hv : dir s.2 t ≠ 0 := by unfold dir;split <;> simp [ht]
    have ha : axis s t u ≠ 0 := by
      intro he
      unfold axis at he
      split at he
      · exact hv (congrFun he 0)
      · exact hv (congrFun he 1)
    have hz := (map_ne_zero_iff coords.symm coords.symm.injective).mpr ha
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (h _ hz))
  · intro h z hz
    have hv := norm_pos_iff.mpr ((map_ne_zero_iff coords coords.injective).mpr hz)
    obtain ⟨s,u,hu,he⟩ := Isolates.Level.axis_covers hv
    have hh := h s _ hv.ne' u hu
    rw [sectionValue,he,coords.symm_apply_apply] at hh
    exact fun he => hh (by simp [polynomial,he])

end Plane.Evolution.PolynomialChart.Rational
