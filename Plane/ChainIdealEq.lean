import Plane.ChainIdeal
import Plane.ChainIdealRE

/-!
# Finite tests for identities in a chain

A word has degree in any one variable bounded by its length.
The sum of all word lengths therefore bounds both polynomials.
An integer grid in the generator variables suffices, while later
indices continue to denote the fixed algebraic constants.
-/
noncomputable section
namespace Plane.Chain
open Isolates.Level (Shape)

namespace IdentityGrid

def degree (p q : Poly) := p.flatten.length + q.flatten.length

def extend (d : ℕ) (l : List Word) :=
  (List.range (d+1)).flatMap fun j => l.map (j :: ·)

def points (d n : ℕ) : List Word := (extend d)^[n] [[]]

def coords (w : Word) (i : ℕ) : ℝ := w.getD i 0

def Restricted (d n : ℕ) (v : ℕ → ℝ) :=
  ∀ i < n, ∃ j < d+1, v i = (j:ℝ)

lemma represent {d n : ℕ} {v : ℕ → ℝ} (h : Restricted d n v) :
    ∃ w ∈ points d n, ∀ i < n, coords w i = v i := by
  induction n generalizing v with
  | zero => exact ⟨[],by simp [points],fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨j,hj,he⟩ := h 0 (by omega)
    obtain ⟨w,hw,hw'⟩ := ih (v := fun i => v (i+1)) (fun i hi => h (i+1) (by omega))
    refine ⟨j::w,?_,?_⟩
    · rw [points,Function.iterate_succ_apply',extend]
      exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨w,hw,rfl⟩⟩
    rintro (_|i) hi
    · exact he.symm
    · simpa only [coords,List.getD_cons_succ] using hw' i (Nat.lt_of_succ_lt_succ hi)

private lemma word_shape {v : ℝ → ℕ → ℝ}
    (h : ∀ i, Shape 1 (fun t => v t i)) (w : Word) :
    Shape w.length (fun t => word (v t) w) := by
  induction w with
  | nil => simpa [word] using Shape.const 1 0
  | cons i w ih =>
    simpa only [word,List.length_cons,List.map_cons,List.prod_cons,Nat.add_comm 1]
      using (h i).mul ih

private lemma poly_shape {v : ℝ → ℕ → ℝ}
    (h : ∀ i, Shape 1 (fun t => v t i)) (p : Poly) :
    Shape p.flatten.length (fun t => value (v t) p) := by
  induction p with
  | nil => simpa [value] using Shape.const 0 0
  | cons w p ih =>
    simp only [value,List.flatten_cons,List.length_append,List.map_cons,List.sum_cons]
    exact ((word_shape h w).weaken (Nat.le_add_right ..)).add
      (ih.weaken (Nat.le_add_left ..))

private lemma env_shape (e n : ℕ) (v : ℕ → ℝ) (i : ℕ) :
    Shape 1 (fun t => env e (Function.update v n t) i) := by
  by_cases hi : i < (get e).1.length
  · by_cases he : i = n
    · subst i
      simpa only [env,ite_eq_left hi,Function.update_self] using Shape.id
    · simp only [env,ite_eq_left hi,Function.update_of_ne he]
      exact Shape.const _ _
  · simp only [env,ite_eq_right hi]
    exact Shape.const _ _

/-- Interpolate one coordinate at a time, starting with the last. -/
lemma unrestricted {e n : ℕ} {p q : Poly}
    (h : ∀ v, Restricted (degree p q) n v → value (env e v) p = value (env e v) q) :
    Equal e p q := by
  induction n with
  | zero => exact fun v => h v (fun _ hi => by omega)
  | succ n ih =>
    apply ih
    intro v hv
    have hp := (poly_shape (env_shape e n v) p).weaken (m := degree p q) (Nat.le_add_right ..)
    have hq := (poly_shape (env_shape e n v) q).weaken (m := degree p q) (Nat.le_add_left ..)
    have hu : ∀ j < degree p q + 1, Restricted (degree p q) (n+1)
        (Function.update v n (j:ℝ)) := by
      intro j hj i hi
      by_cases he : i = n
      · exact ⟨j,hj,by rw [he,Function.update_self]⟩
      rw [Function.update_of_ne he]
      exact hv i (by omega)
    simpa only [Function.update_eq_self] using hp.equal hq (fun j hj => h _ (hu j hj)) (v n)

lemma equal_iff (e : ℕ) (p q : Poly) :
    Equal e p q ↔ ∀ w ∈ points (degree p q) (get e).1.length,
      value (env e (coords w)) p = value (env e (coords w)) q := by
  refine ⟨fun h w _ => h _,fun h => unrestricted (n := (get e).1.length) ?_⟩
  intro v hv
  obtain ⟨w,hw,he⟩ := represent hv
  have hu : env e (coords w) = env e v := by
    funext i
    unfold env
    split
    · exact he i ‹_›
    · rfl
  rw [← hu]
  exact h w hw

variable {α : Type} [Primcodable α]

lemma degree_pr : Primrec₂ degree := by
  have h : Primrec (fun p : Poly => p.flatten.length) :=
    Primrec.list_length.comp Primrec.list_flatten
  exact (Primrec.nat_add.comp (h.comp .fst) (h.comp .snd)).to₂

lemma extend_pr : Primrec₂ extend := by
  have hr := Primrec.list_range.comp
    (Primrec.succ.comp (Primrec.fst (α := ℕ) (β := List Word)))
  exact (Primrec.list_flatMap (g := fun a j => a.2.map (j :: ·)) hr
    (Primrec.list_map (g := fun a w => a.2 :: w) (Primrec.snd.comp .fst)
      (Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd).to₂).to₂).to₂

lemma points_pr : Primrec₂ points :=
  (Primrec.nat_iterate (h := fun a => extend a.1) .snd (.const [[]])
    (extend_pr.comp (Primrec.fst.comp .fst) .snd).to₂).to₂


open Focal.Exact (Known algebraicNames)

lemma test_re {e : α → ℕ} {p q : α → Poly} {l : α → List Word}
    (he : Primrec e) (hp : Primrec p) (hq : Primrec q) (hl : Primrec l) :
    REPred (fun a => ∀ w ∈ l a,
      value (env (e a) (coords w)) (p a) = value (env (e a) (coords w)) (q a)) := by
  let v (a : α × ℕ) := coords ((l a.1).getD a.2 [])
  have hw : Primrec (fun a : α × ℕ => (l a.1).getD a.2 []) :=
    (Primrec.list_getD []).comp (hl.comp .fst) .snd
  have hv : algebraicNames.Known (fun x : (α × ℕ) × ℕ => v x.1 x.2) :=
    Known.nat _ ((Primrec.list_getD 0).comp (hw.comp .fst) .snd)
  have h (f : α → Poly) (hf : Primrec f) :=
    env_known (v := v) (he.comp .fst) (hf.comp .fst) hv
  apply (Euler.enum_all (P := fun a i =>
    value (env (e a) (v (a,i))) (p a) = value (env (e a) (v (a,i))) (q a))
      (Primrec.list_length.comp hl) ((h p hp).eq_re (h q hq))).of_eq
  intro a
  constructor
  · intro ht w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
    simpa only [v,List.getD_eq_getElem _ _ hi] using ht i hi
  · intro ht i hi
    simp only [v,List.getD_eq_getElem _ _ hi]
    exact ht _ (List.getElem_mem hi)

end IdentityGrid

open IdentityGrid in
theorem equal_re : REPred (fun a : ℕ × Poly × Poly => Equal a.1 a.2.1 a.2.2) := by
  simp only [equal_iff]
  have he := Primrec.fst (α := ℕ) (β := Poly × Poly)
  have hp := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := Poly × Poly))
  have hq := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := Poly × Poly))
  exact test_re he hp hq (points_pr.comp (degree_pr.comp hp hq)
    (Primrec.list_length.comp (Primrec.fst.comp (get_pr.comp he))))

end Plane.Chain
