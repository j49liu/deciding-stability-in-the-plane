import Plane.Chain

/-!
# Differentiating polynomial expressions in a Noetherian chain

Each word uses only finitely many generators. Their differential
equations can hold on different neighborhoods of zero. The product
rule takes the intersection of just the neighborhoods used in the
current word, and each further derivative repeats that argument.
-/
noncomputable section
namespace Plane.Chain
open Filter Topology

theorem word_cons (v : ℕ → ℝ) (i : ℕ) (w : Word) :
    word v (i :: w) = v i * word v w := by
  simp [word]

theorem word_append (v : ℕ → ℝ) (w u : Word) :
    word v (w ++ u) = word v w * word v u := by
  simp [word,List.prod_append]

theorem value_cons (v : ℕ → ℝ) (w : Word) (p : Poly) :
    value v (w :: p) = word v w + value v p := by
  simp [value]

theorem value_append (v : ℕ → ℝ) (p q : Poly) :
    value v (p ++ q) = value v p + value v q := by
  simp [value,List.sum_append]

theorem value_replicate (v : ℕ → ℝ) (p : Poly) (s : ℕ) :
    value v (List.replicate s p).flatten = (s:ℝ) * value v p := by
  induction s with
  | zero => simp [value]
  | succ s ih =>
    rw [List.replicate_succ,List.flatten_cons,value_append,ih,Nat.cast_succ]
    ring

theorem along_eq (v : ℕ → ℝ) (e s i : ℕ) :
    value v (along e s i) = value v (row e i).2.1 + (s:ℝ) * value v (row e i).2.2 := by
  rw [along,value_append,value_replicate]

private theorem map_append (v : ℕ → ℝ) (p : Poly) (w : Word) :
    value v (p.map (fun m => m ++ w)) = value v p * word v w := by
  induction p with
  | nil => simp [value]
  | cons m p ih =>
    rw [List.map_cons,value_cons,word_append,ih,value_cons,add_mul]

private theorem map_cons (v : ℕ → ℝ) (i : ℕ) (p : Poly) :
    value v (p.map (i :: ·)) = v i * value v p := by
  induction p with
  | nil => simp [value]
  | cons w p ih =>
    rw [List.map_cons,value_cons,word_cons,ih,value_cons,mul_add]

theorem termDiff_cons (v : ℕ → ℝ) (D : ℕ → Poly) (i : ℕ) (w : Word) :
    value v (termDiff D (i :: w)) =
      value v (D i) * word v w + v i * value v (termDiff D w) := by
  rw [termDiff,value_append,map_append,map_cons]

variable {D : ℕ → Poly} {v : ℕ → ℝ → ℝ}

theorem word_deriv
    (hd : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (v i) (value (fun j => v j t) (D i)) t)
    (w : Word) : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun u => word (fun i => v i u) w)
      (value (fun i => v i t) (termDiff D w)) t := by
  induction w with
  | nil =>
    filter_upwards with t
    simpa [word,value,termDiff] using hasDerivAt_const t (1:ℝ)
  | cons i w ih =>
    filter_upwards [hd i,ih] with t hi hw
    simp only [word_cons,termDiff_cons]
    exact hi.mul hw

theorem value_deriv
    (hd : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (v i) (value (fun j => v j t) (D i)) t)
    (p : Poly) : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun u => value (fun i => v i u) p)
      (value (fun i => v i t) (diff D p)) t := by
  induction p with
  | nil =>
    filter_upwards with t
    simpa [value,diff] using hasDerivAt_const t (0:ℝ)
  | cons w p ih =>
    filter_upwards [word_deriv hd w,ih] with t hw hp
    simp only [value_cons,diff,List.flatMap_cons,value_append]
    exact hw.add hp

theorem iterated_value
    (hd : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (v i) (value (fun j => v j t) (D i)) t)
    (p : Poly) (n : ℕ) :
    iteratedDeriv n (fun t => value (fun i => v i t) p) 0 =
      value (fun i => v i 0) ((diff D)^[n] p) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have he : deriv (fun t => value (fun i => v i t) p) =ᶠ[𝓝 0]
        fun t => value (fun i => v i t) (diff D p) :=
      (value_deriv hd p).mono fun _ ht => ht.deriv
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq n,Function.iterate_succ_apply,ih]

theorem sample_eq {e s : ℕ} {v : ℕ → ℝ → ℝ} (hv : ∀ i, v i 0 = initial e i)
    (hd : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (v i) (value (fun j => v j t) (along e s i)) t)
    (k : Fin 2) (n : ℕ) :
    iteratedDeriv n (fun t => value (fun i => v i t) (field e k)) 0 = sample e s k n := by
  rw [iterated_value hd,show (fun i => v i 0) = initial e from funext hv]
  rfl

end Plane.Chain
