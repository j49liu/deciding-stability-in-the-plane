import Plane.FoliateDecision
import Plane.FoliateReduce

/-!
# Searching all exceptional directions

For a bound on the height, only the roots of the exceptional polynomial
and the two axial directions need further tests. Extra directions in
the candidate list are harmless.
-/
noncomputable section
namespace Plane.Foliate
open Euler Euler.Net AlgebraicSeries BlowupJet Filter Topology
open Focal.Exact (algebraicNames)
open Resolve (Jet)

def origin : ℕ := (algebraicNames.rat 0).choose

@[simp] theorem origin_eq : algebraicNames.val origin = 0 := by
  simpa [origin] using (algebraicNames.rat 0).choose_spec

def Scan (e : ℕ) (P : Bool → ℕ → Prop) :=
  P false origin ∧ P true origin ∧ ∃ m : ℕ, ∃ L : Axis.Labels,
    (Axis.Cover false e m true L ∨ Axis.Cover false e m false L) ∧
    ∀ i < L.length, P false (L.getD i (0,0)).1

variable {A : Jet} {e m : ℕ} {c : ℝ} {s : Bool}

theorem leading_nontrivial (h : Leading m (numerator s c A)) : A ≠ 0 := by
  intro he
  have hl : AtLeast (m+1) A := fun _ _ => by rw [he];rfl
  obtain ⟨j,hj⟩ := h.2
  exact hj (hl.numerator_divisible m j (Nat.lt_succ_self m))

theorem candidates {i : Bool} {L : Axis.Labels} (h : Axis.Cover s e m i L)
    (he : Coefficients machine e A) (hn : ¬Terminal (child A s c m) false) :
    ∃ r ∈ L, c = algebraicNames.val r.1 := by
  obtain ⟨hl,_,hi,hL⟩ := h.spec he
  have hq : if i then numerator s c A (m,0) = 0 else numerator s c A (m,0) 0 = 0 := by
    split
    · rename_i hi'
      have hu := hi.mp hi'
      obtain ⟨d,ho⟩ := Resolve.order_exists (leading_nontrivial (hl c))
      have hv := ((hl c).transverse ho).mp ((exceptional_identical ..).mpr hu)
      by_contra hz
      exact hn (Or.inr ⟨(new_inv_iff (hl c) ho).mpr hv,.inl (by
        simpa [child,divide] using hz)⟩)
    · by_contra hz
      exact hn (Or.inl (by simpa [child,divide] using hz))
  obtain ⟨r,hr,hc,_⟩ := (hL c).mp hq
  exact ⟨r,hr,hc⟩

def Everywhere (A : Jet) (Q : Bool → ℝ → Jet → Prop) :=
  ∀ s c, (s = true → c = 0) → ∃ m, Leading m (numerator s c A) ∧ Q s c (child A s c m)

theorem scan_iff {P : Bool → ℕ → Prop} {Q : Bool → ℝ → Jet → Prop}
    (he : Coefficients machine e A)
    (hp : ∀ s r m, (s = true → algebraicNames.val r = 0) →
      Leading m (numerator s (algebraicNames.val r) A) →
        (P s r ↔ Q s (algebraicNames.val r) (child A s (algebraicNames.val r) m)))
    (ht : ∀ c B, c ≠ 0 → Terminal B false → Q false c B) :
    Scan e P ↔ Everywhere A Q := by
  constructor
  · rintro ⟨h₀,h₁,m,L,hu,hw⟩ s c hc
    obtain ⟨i,hi⟩ : ∃ i, Axis.Cover false e m i L :=
      hu.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    have hl := (hi.spec he).1
    have hn := leading_nontrivial (hl 0)
    have hcenter (s : Bool) (h : P s origin) :
        ∃ m, Leading m (numerator s 0 A) ∧ Q s 0 (child A s 0 m) := by
      obtain ⟨j,hj⟩ := leading_exists
        (raw_ne_zero (a := true) (s := s) (c := algebraicNames.val origin) hn)
      have hk : Leading j (numerator s (algebraicNames.val origin) A) := hj
      have hq := (hp s origin j (fun _ => origin_eq) hk).mp h
      rw [origin_eq] at hk hq
      exact ⟨_,hk,hq⟩
    by_cases hz : c = 0
    · subst c;cases s
      · exact hcenter _ h₀
      · exact hcenter _ h₁
    obtain rfl : s = false := by cases s; rfl;exact (hz (hc rfl)).elim
    refine ⟨m,hl c,?_⟩
    by_cases hb : Terminal (child A false c m) false
    · exact ht _ _ hz hb
    obtain ⟨r,hr,rfl⟩ := candidates hi he hb
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hr
    have hq := hw j hj
    rw [List.getD_eq_getElem _ _ hj] at hq
    exact (hp _ _ _ (by simp) (hl _)).mp hq
  · intro hh
    have hq (s : Bool) (r : ℕ) (hr : s = true → algebraicNames.val r = 0) : P s r := by
      obtain ⟨m,hm,hv⟩ := hh _ _ hr
      exact (hp s r m hr hm).mpr hv
    obtain ⟨_,hl,_⟩ := hh false 0 (by simp)
    obtain ⟨m,i,L,hi⟩ := Axis.cover_exists he (leading_nontrivial hl) false
    refine ⟨hq _ _ (by simp),hq _ _ (by simp),m,L,?_,fun _ _ => hq _ _ (by simp)⟩
    cases i
    · exact .inr hi
    · exact .inl hi

end Plane.Foliate
