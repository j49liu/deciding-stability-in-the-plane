import Plane.IsolateLevel

/-! # Checking bivariate polynomial identities on an integer grid -/
noncomputable section
namespace Plane.Isolates.Level
open Polynomial Finset

def Shape (n : ℕ) (f : ℝ → ℝ) :=
  ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = f t

namespace Shape

variable {m n : ℕ} {f g : ℝ → ℝ}

theorem const (x : ℝ) (n : ℕ) : Shape n (fun _ => x) := ⟨C x,by simp,by simp⟩

theorem id : Shape 1 (fun t => t) := ⟨X,by simp,by simp⟩

theorem weaken (hf : Shape n f) (h : n ≤ m) : Shape m f := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp.trans h,he⟩

theorem add (hf : Shape n f) (hg : Shape n g) : Shape n (fun t => f t + g t) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hd⟩ := hg
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),by simp [he,hd]⟩

theorem sub (hf : Shape n f) (hg : Shape n g) : Shape n (fun t => f t - g t) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hd⟩ := hg
  exact ⟨p-q,(natDegree_sub_le _ _).trans (max_le hp hq),by simp [he,hd]⟩

theorem mul (hf : Shape n f) (hg : Shape m g) : Shape (n+m) (fun t => f t * g t) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hd⟩ := hg
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [he,hd]⟩

theorem pow (hf : Shape n f) (k : ℕ) : Shape (n*k) (fun t => f t ^ k) := by
  induction k with
  | zero => simpa using const 1 0
  | succ k ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul hf

theorem equal (hf : Shape n f) (hg : Shape n g)
    (hz : ∀ i < n+1, f i = g i) : ∀ t, f t = g t := by
  obtain ⟨p,hp,he⟩ := hf.sub hg
  have heq : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun i : Fin (n+1) => (i.val:ℝ))
    (fun i j hij => Fin.ext (Nat.cast_injective hij))
    (fun i => (he _).trans (sub_eq_zero.mpr (hz _ i.isLt))) (by simpa using Nat.lt_succ_of_le hp)
  intro t
  exact sub_eq_zero.mp ((he t).symm.trans (by simp [heq]))

end Shape

abbrev Fn := ℝ → ℝ → ℝ
def Degree (n : ℕ) (f : Fn) :=
  ∀ t, Shape n (f t) ∧ Shape n (fun u => f u t)

namespace Degree

variable {m n : ℕ} {f g : Fn}

theorem const (x : ℝ) (n : ℕ) : Degree n (fun _ _ => x) :=
  fun _ => ⟨Shape.const _ _,Shape.const _ _⟩

theorem fst : Degree 1 (fun t _ => t) := fun _ => ⟨Shape.const _ _,Shape.id⟩
theorem snd : Degree 1 (fun _ u => u) := fun _ => ⟨Shape.id,Shape.const _ _⟩

theorem weaken (hf : Degree n f) (h : n ≤ m) : Degree m f :=
  fun t => ⟨(hf t).1.weaken h,(hf t).2.weaken h⟩

theorem add (hf : Degree n f) (hg : Degree n g) :
    Degree n (fun t u => f t u + g t u) :=
  fun t => ⟨(hf t).1.add (hg t).1,(hf t).2.add (hg t).2⟩

theorem sub (hf : Degree n f) (hg : Degree n g) :
    Degree n (fun t u => f t u - g t u) :=
  fun t => ⟨(hf t).1.sub (hg t).1,(hf t).2.sub (hg t).2⟩

theorem mul (hf : Degree n f) (hg : Degree m g) :
    Degree (n+m) (fun t u => f t u * g t u) :=
  fun t => ⟨(hf t).1.mul (hg t).1,(hf t).2.mul (hg t).2⟩

theorem pow (hf : Degree n f) (k : ℕ) :
    Degree (n*k) (fun t u => f t u ^ k) :=
  fun t => ⟨(hf t).1.pow k,(hf t).2.pow k⟩

theorem sum {ι : Type} (s : Finset ι) {f : ι → Fn} (hf : ∀ i ∈ s, Degree n (f i)) :
    Degree n (fun t u => ∑ i ∈ s, f i t u) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [sum_empty]; exact const 0 _
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (by simp)).add (ih (fun i hi => hf i (by simp [hi])))

theorem code (p : Code) : Degree (weight p) (run p) := by
  induction p with
  | nil => simpa only [weight_nil,show run [] = fun _ _ => 0 by funext; simp] using const 0 0
  | cons a p ih =>
    rw [weight_cons,show run (a::p) = _ from funext fun t => funext (run_cons a p t)]
    exact ((((const _ 0).mul (fst.pow _)).mul (snd.pow _)).weaken (by omega)).add
      (ih.weaken (by omega))

theorem slope_code (p : Code) : Degree (weight p) (slope p) := by
  induction p with
  | nil => simpa only [weight_nil,show slope [] = fun _ _ => 0 by funext; simp] using const 0 0
  | cons a p ih =>
    rw [weight_cons,show slope (a::p) = _ from funext fun t => funext (slope_cons a p t)]
    exact (((((const _ 0).mul (fst.pow _)).mul (const _ 0)).mul (snd.pow _)).weaken
      (by omega)).add (ih.weaken (by omega))

theorem equal (hf : Degree n f) (hg : Degree n g)
    (hz : ∀ i < n+1, ∀ j < n+1, f i j = g i j) : ∀ t u, f t u = g t u := by
  intro t u
  exact (hf u).2.equal (hg u).2 (fun i hi => (hf i).1.equal (hg i).1 (hz _ hi) u) t

end Degree

def count (p A B R : Code) (j : ℕ) := weight p + weight A + weight B + weight R + j + 2

def CheckRegular (p A B R : Code) (j : ℕ) :=
  ∀ i < count p A B R j + 1, ∀ k < count p A B R j + 1, Regular p A B R j i k

theorem CheckRegular.out {p A B R : Code} {j : ℕ} (h : CheckRegular p A B R j) :
    ∀ t u, Regular p A B R j t u := by
  have hu : Degree (weight R) (fun t _ => run R t 0) :=
    fun _ => ⟨Shape.const _ _,(Degree.code R 0).2⟩
  have hl := (Degree.code p).mul (Degree.code A)
  have ht := ((Degree.snd.mul ((Degree.const 1 1).sub Degree.snd)).mul
    (Degree.slope_code p)).mul (Degree.code B)
  have hr := (Degree.fst.pow j).mul hu
  let n := count p A B R j
  apply Degree.equal (n := n) ((hl.weaken (by unfold n count; omega)).add
    (ht.weaken (by unfold n count; omega))) (hr.weaken (by unfold n count; omega))
  exact h

end Plane.Isolates.Level
