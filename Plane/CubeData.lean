import Plane.CubeUpper

/-! # Mixed-derivative tables on rational cubes in finite dimension -/
noncomputable section
namespace Plane.Euler.Cube.Data
open Scalar.Numeric Metric
open scoped ContDiff

variable {n : ℕ}

def axis (i : Fin n) : V n := Pi.single i 1

def mixed : List (Fin n) → (V n → ℝ) → V n → ℝ
  | [], f => f
  | i :: w, f => fun z => fderiv ℝ (mixed w f) z (axis i)

abbrev Query (n : ℕ) := ℕ × ℕ × List (Fin n) × ℕ

def Tabulates (g : V n → ℝ) (R d m : ℕ) (T : List QCode) : Prop :=
  0 < m ∧ T.length = count n R 1 m ∧ ∀ x : V n, ‖x‖ ≤ (R:ℝ) →
    (∃ j < T.length, ‖x - pt n (net n R 1 m j)‖ < (2:ℝ)/m) ∧
    ∀ j, ∀ hj : j < T.length, ‖x - pt n (net n R 1 m j)‖ ≤ (2:ℝ)/m →
      |val T[j] - g x| ≤ (1:ℝ)/d

def Uniform (f : ℕ → V n → ℝ) :=
  ∃ (M : Query n → ℕ) (T : Query n → List QCode), Primrec M ∧ Computable T ∧
    ∀ (e R : ℕ) (w : List (Fin n)) (d : ℕ), 0 < d →
      Tabulates (mixed w (f e)) R d (M (e,R,w,d)) (T (e,R,w,d))

abbrev Answer := ℕ × List QCode

structure Source (n : ℕ) where
  read : Query n → Answer → Prop
  re : REPred (fun p : Query n × Answer => read p.1 p.2)

structure Good (s : Source n) (e : ℕ) (f : V n → ℝ) : Prop where
  get : ∀ R w d, 0 < d → ∃ t, s.read (e,R,w,d) t
  accept : ∀ R w d, 0 < d → ∀ t, s.read (e,R,w,d) t →
    Tabulates (mixed w f) R d t.1 t.2

theorem of_uniform {f : ℕ → V n → ℝ} (h : Uniform f) :
    ∃ s : Source n, ∀ e, Good s e (f e) := by
  obtain ⟨M,T,hM,hT,ha⟩ := h
  have hr : REPred (fun p : Query n × Answer => (M p.1, T p.1) = p.2) :=
    Partrec.comp (Primrec.eq (α := Answer)).computablePred.to_re
      (((hM.to_comp.pair hT).comp .fst).pair .snd)
  refine ⟨⟨fun q t => (M q,T q) = t,hr⟩,fun e => ⟨fun R w d _ => ⟨_,rfl⟩,?_⟩⟩
  rintro R w d hd t rfl
  exact ha e R w d hd

def caps (s : Source n) (w : List (Fin n)) (e R N : ℕ) :=
  ∃ t : Answer, s.read (e,R,w,1) t ∧
    ∀ j < t.2.length, |val (t.2.getD j (natQ 0))| < N

variable {α : Type} [Primcodable α] {e R N d i : α → ℕ}

theorem caps_re (s : Source n) (w : List (Fin n)) (he : Primrec e) (hR : Primrec R)
    (hN : Primrec N) : REPred (fun a => caps s w (e a) (R a) (N a)) := by
  unfold caps
  apply enum_exists
  have ht := Primrec.snd.comp (Primrec.snd (α := α) (β := Answer))
  apply both (Euler.pre s.re (((he.comp .fst).pair ((hR.comp .fst).pair
    ((Primrec.const w).pair (.const 1)))).pair .snd))
  apply enum_all (Primrec.list_length.comp ht)
  have hv := (Primrec.list_getD (natQ 0)).comp (ht.comp .fst) .snd
  exact ((ltQ_pr.comp (absQ_pr.comp hv) (natQ_pr.comp ((hN.comp .fst).comp .fst))).of_eq
    (fun _ => by simp [ltQ_iff])).computablePred.to_re

variable {s : Source n} {k : ℕ} {f : V n → ℝ}

theorem Good.caps_eventually (h : Good s k f) (R : ℕ) (w : List (Fin n)) :
    ∀ᶠ N in Filter.atTop, caps s w k R N := by
  obtain ⟨t,ht⟩ := h.get R w 1 one_pos
  obtain ⟨b,hb⟩ := ((Set.finite_Iio t.2.length).image
    (fun j => |val (t.2.getD j (natQ 0))|)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt b
  filter_upwards [Filter.eventually_ge_atTop n] with N hN
  exact ⟨t,ht,fun j hj => (hb ⟨j,hj,rfl⟩).trans_lt
    (hn.trans_le (Nat.cast_le.mpr hN))⟩

theorem Good.bound (h : Good s k f) {r N : ℕ} {w : List (Fin n)}
    (hc : caps s w k r N) {x : V n} (hx : ‖x‖ ≤ r) :
    |mixed w f x| ≤ N + (1:ℝ) := by
  obtain ⟨t,ht,hn⟩ := hc
  obtain ⟨⟨j,hj,hj'⟩,hp⟩ := (h.accept r w 1 one_pos t ht).2.2 x hx
  specialize hn j hj
  rw [List.getD_eq_getElem _ _ hj] at hn
  have hu := hp j hj hj'.le
  rw [Nat.cast_one,div_one,abs_sub_comm] at hu
  exact (abs_le.mpr ⟨by linarith [(abs_lt.mp hn).1,(abs_le.mp hu).1],
    by linarith [(abs_lt.mp hn).2,(abs_le.mp hu).2]⟩)

end Plane.Euler.Cube.Data
