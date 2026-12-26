import Plane.IsolateCriterion
import Plane.Growth

/-! # Restricting the Taylor jet to four sides of a shrinking square -/
noncomputable section
namespace Plane.Isolates.Level
open Euler.Net Finset Polynomial Set

abbrev Side := Bool × Bool

def dir {R : Type} [Ring R] (s : Bool) (t : R) := if s then t else -t
def other {R : Type} [Ring R] (t u : R) := t * (u + u - 1)
def axis {R : Type} [Ring R] (s : Side) (t u : R) : Fin 2 → R :=
  if s.1 then ![dir s.2 t,other t u] else ![other t u,dir s.2 t]

lemma axis_norm (s : Side) {t u : ℝ} (ht : 0 < t) (hu : u ∈ unit) :
    ‖axis s t u‖ = t := by
  have hh : |other t u| ≤ t := by
    rw [other,abs_mul,abs_of_pos ht]
    apply mul_le_of_le_one_right ht.le
    exact abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hd : |dir s.2 t| = t := by unfold dir; split <;> simp [abs_of_pos ht]
  rw [norm_point]
  unfold axis
  split <;> simp [hd,max_eq_left hh,max_eq_right hh]

private lemma edge {a b t : ℝ} (ht : 0 < t) (ha : |a| = t) (hb : |b| ≤ t) :
    ∃ s : Bool, ∃ u ∈ unit, dir s t = a ∧ other t u = b := by
  obtain ⟨s,hs⟩ : ∃ s : Bool, dir s t = a := by
    rcases le_total 0 a with h|h
    · exact ⟨true,by simp [dir,← ha,abs_of_nonneg h]⟩
    · exact ⟨false,by simp [dir,← ha,abs_of_nonpos h]⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  refine ⟨s,(b+t)/(2*t),⟨div_nonneg (by linarith) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩,hs,?_⟩
  unfold other
  field_simp
  ring

lemma axis_covers {z : Pt} (hz : 0 < ‖z‖) :
    ∃ s : Side, ∃ u ∈ unit, axis s ‖z‖ u = z := by
  rcases le_total |z 1| |z 0| with h|h
  · have he : |z 0| = ‖z‖ := by rw [norm_point,max_eq_left h]
    obtain ⟨s,u,hu,hs,ho⟩ := edge hz he (h.trans_eq he)
    refine ⟨(true,s),u,hu,?_⟩
    funext i
    fin_cases i <;> simp [axis,hs,ho]
  · have he : |z 1| = ‖z‖ := by rw [norm_point,max_eq_right h]
    obtain ⟨s,u,hu,hs,ho⟩ := edge hz he (h.trans_eq he)
    refine ⟨(false,s),u,hu,?_⟩
    funext i
    fin_cases i <;> simp [axis,hs,ho]

lemma axis_degree (s : Side) (i : Fin 2) :
    Degree 2 (fun t u : ℝ => axis s t u i) := by
  have ha : Degree 2 (fun t _ : ℝ => dir s.2 t) := by
    unfold dir
    split
    · exact Degree.fst.weaken (by omega)
    · simpa only [zero_sub] using (Degree.const 0 2).sub (Degree.fst.weaken (by omega))
  have hb : Degree 2 (fun t u : ℝ => other t u) :=
    Degree.fst.mul ((Degree.snd.add Degree.snd).sub (Degree.const 1 1))
  unfold axis
  split <;> fin_cases i <;> first | exact ha | exact hb

def entry (v : Coeff) (i : Fin 2) := if i = 0 then v.1 else v.2

def component {R : Type} [CommRing R] (c : ℕ → R) (s : Side) (n T : ℕ) (i : Fin 2)
    (t u : R) := ∑ k ∈ range (n+1), ∑ j ∈ range (k+1),
      (axis s t u 0 ^ j * axis s t u 1 ^ (k-j)) * c (entry (atIndex T k j) i)

def squares (s : Side) (n T : ℕ) (t u : ℝ) :=
  (component read s n T 0 t u)^2 + (component read s n T 1 t u)^2

theorem component_eq (s : Side) (n T : ℕ) (i : Fin 2) (t u : ℝ) :
    component read s n T i t u = polynomial read n T (axis s t u) i := by
  simp only [polynomial,homogeneous,component,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [entry]

theorem component_degree (s : Side) (n T : ℕ) (i : Fin 2) :
    Degree (2*n) (component read s n T i) := by
  unfold component
  apply Degree.sum
  intro k hk
  apply Degree.sum
  intro j hj
  have h := mem_range.mp hk
  have h' := mem_range.mp hj
  exact ((((axis_degree s 0).pow j).mul ((axis_degree s 1).pow (k-j))).mul
    (Degree.const _ 0)).weaken (by omega)

theorem squares_degree (s : Side) (n T : ℕ) :
    Degree (4*n) (squares s n T) :=
  (((component_degree s n T 0).pow 2).add ((component_degree s n T 1).pow 2)).weaken (by omega)

def coord (i : ℕ) : Bi := C (C (lift i))

lemma axis_bi (s : Side) (i : Fin 2) (t u : ℝ) :
    ev t u (axis s (C X : Bi) X i) = axis s t u i := by
  rcases s with ⟨_|_,_|_⟩ <;> fin_cases i <;> simp [axis,dir,other]

lemma squares_bi (s : Side) (n T : ℕ) :
    ∃ P : Bi, ∀ t u, ev t u P = squares s n T t u := by
  refine ⟨(component coord s n T 0 (C X) X)^2 + (component coord s n T 1 (C X) X)^2,
    fun t u => ?_⟩
  simp only [squares,component,_root_.map_add,_root_.map_pow,_root_.map_sum,
    _root_.map_mul,axis_bi,coord,ev_C,run_C,lift_coe]

end Plane.Isolates.Level
