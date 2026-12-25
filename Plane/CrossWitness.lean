import Plane.Score
import Plane.CrossGrowth

/-! # Positive lattice witnesses for an arbitrary enumerable relation -/
noncomputable section
namespace Plane.Cross
open Scalar Scalar.Penalty Real

theorem height_regular {ι : Type} [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ}
    (hF : SineRing F) (D L : ℕ) : Regular (height F D L) := by
  have hn (i) : Regular (fun _ => Nest.step D i) := by
    induction i with
    | zero => exact .var
    | succ i ih => exact (Regular.var.pow D).mul ih.sin
  let u (i : Space ι) (_ : ℕ) (x : ℝ) := pack L (path ι D x) i
  have hu (i : Space ι) : Regular (u i) := by
    cases i with
    | none => exact .nat L
    | some i => exact hn (rank i)
  have hg (i) : Regular (fun e x => gate (steep ι) (u i e x)) := by
    simpa [gate,pulse] using (Regular.const 16).mul
      (((Regular.nat (steep ι)).mul (hu i)).pulse 0)
  have hs (s : Finset ι) :
      Regular (fun e x => ∑ i ∈ s, gate (steep ι) (u (some (some (some i))) e x)) := by
    classical
    induction s using Finset.induction with
    | empty => simpa using Regular.const 0
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hg _).add ih
  exact ((Regular.of_ring (base_ring hF) hu).add (hs Finset.univ)).add ((hn (len ι)).pow 2)

theorem origin {ι : Type} [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ}
    (D L e : ℕ) (hF : F e 0 = 0) :
    height F D L e 0 = 36 + 16*(Fintype.card ι:ℝ) := by
  have hz (i) : Nest.step D i 0 = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [Nest.step,ih]
  have h : F e (fun _ => 0) = 0 := hF
  simp [height,score,base,clock,pack,path,hz,h,gate]
  ring

structure Witness (U : ℕ → ℕ → Prop) where
  m : ℕ
  F : ℕ → (Option (Option (Fin m)) → ℝ) → ℝ
  ring : SineRing F
  origin : ∀ e, F e 0 = 0
  gap : ∀ e k, (∀ i, 0 < k i) → |F e (Penalty.lattice k)| < 1 → F e (Penalty.lattice k) = 0
  code : ℕ → ℕ → Option (Fin m) → ℕ
  label : ∀ e n, code e n none = n+1
  positive : ∀ e n i, 0 < code e n i
  zero : ∀ e n, U e n → F e (Penalty.lattice (code e n)) = 0
  decode : ∀ e k, (∀ i, 0 < k i) → F e (Penalty.lattice k) = 0 →
    ∃ n, U e n ∧ k = code e n

theorem witness_exists {U : ℕ → ℕ → Prop} (h : Enumerable U) : Nonempty (Witness U) := by
  obtain ⟨m,_,P,hp⟩ := OAI.SingleFold.main 2 (by decide) {a | U (a 0) (a 1)} h.vector
  have hrep (e n : ℕ) : U e n ↔ ∃ w, penaltyEval P e n w = 0 := (hp ![e,n]).1
  have huniq (e n : ℕ) (v w : Fin m → ℕ)
      (hv : penaltyEval P e n v = 0) (hw : penaltyEval P e n w = 0) : v = w :=
    (hp ![e,n]).2 v w hv hw
  choose w hw using show ∀ e n, ∃ w, U e n → penaltyEval P e n w = 0 from by
    intro e n
    by_cases h : U e n
    · obtain ⟨w,hw⟩ := (hrep e n).mp h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0,fun hu => (h hu).elim⟩
  obtain ⟨a,G,hG,h₀,hg⟩ := Score.residual_exists P
  let shift (X : Score.Coordinates m → ℝ) (i : Score.Coordinates m) :=
    match i with
    | none => X none
    | some i => X (some i) - X none
  let F (e : ℕ) (X : Score.Coordinates m → ℝ) := G e (shift X)
  have hs : SineRing F := by
    have hi (i) : Sine (fun _ X => shift X i) := by
      cases i with
      | none => exact .coord none
      | some j => exact (Sine.coord (some j)).sub (.coord none)
    exact (hG _ hi).ring
  have hshift (k : Option (Fin m) → ℕ) (hk : ∀ i, 0 < k i) :
      shift (Penalty.lattice k) = Penalty.lattice (fun i => k i - 1) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      change π*k i-π = π*((k i-1:ℕ):ℝ)
      rw [Nat.cast_sub (hk i),Nat.cast_one]
      ring
  have he (e : ℕ) (k : Option (Fin m) → ℕ) (hk : ∀ i, 0 < k i) :
      F e (Penalty.lattice k) = π^a * (residual P e (fun i => k i-1) : ℝ) := by
    unfold F
    rw [hshift k hk,hg]
  let c (e n : ℕ) (i : Option (Fin m)) := code n (w e n) i+1
  refine ⟨m,F,hs,?_,?_,c,fun _ _ => rfl,fun _ _ _ => Nat.succ_pos _,?_,?_⟩
  · intro e
    have h : shift 0 = 0 := by funext i; cases i <;> simp [shift]
    exact (congrArg (G e) h).trans (h₀ e)
  · intro e k hk ht
    rw [he e k hk] at ht ⊢
    rw [int_gap a ht,Int.cast_zero,mul_zero]
  · intro e n hu
    rw [he e (c e n) (fun _ => Nat.succ_pos _)]
    have hh : (fun i => c e n i - 1) = code n (w e n) := by funext i; exact Nat.add_sub_cancel _ _
    rw [hh,show residual P e (code n (w e n)) = 0 from hw e n hu,Int.cast_zero,mul_zero]
  · intro e k hk ht
    rw [he e k hk] at ht
    have hu : penaltyEval P e (k none - 1) (fun i => k (some i)-1) = 0 :=
      int_gap a (show |π^a * (residual P e (fun i => k i-1) : ℝ)| < 1 by rw [ht]; norm_num)
    have ha := (hrep _ _).mpr ⟨_,hu⟩
    have hv := huniq _ _ _ _ hu (hw _ _ ha)
    refine ⟨_,ha,?_⟩
    funext i
    cases i with
    | none => exact (Nat.sub_add_cancel (hk none)).symm
    | some i =>
      change k (some i) = w e (k none - 1) i + 1
      rw [← hv]
      exact (Nat.sub_add_cancel (hk _)).symm

end Plane.Cross
