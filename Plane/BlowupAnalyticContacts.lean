import Plane.BlowupAnalyticAxis
import Plane.BlowupRoots
import Plane.BlowupJetUniversal
import Plane.ResolveProduct

/-!
# Effective detection of exceptional contacts and singularities

The certificate uses a table through degree m only. It first determines
whether the whole branch is invariant. In the invariant case it lists
the singularities, and otherwise all contacts, including singularities.
-/

noncomputable section
namespace Plane.BlowupJet.Axis
open Euler Euler.Net AlgebraicSeries Focal.Exact BlowupRoots

abbrev Labels := List (ℕ × ℕ)

variable {A : Index → Pt} {e m T : ℕ} {s : Bool} {L : Labels}

theorem algebraic (h : Coefficients machine e A) (s : Bool) (m : ℕ) (k : Fin 2) (j : ℕ) :
    IsAlgebraic ℚ ((exceptional s 0 A m k).coeff j) := by
  obtain ⟨u,hu⟩ := algebraicNames.rat 0
  rw [Rat.cast_zero] at hu
  have hc := transformed_coeff h true s u
  obtain ⟨a,ha⟩ := hc.get m j
  have hv : vector a = numerator s (algebraicNames.val u) A (m,j) :=
    hc.exactCoeff m j a ha
  rw [exceptional_coeff,← hu,← hv]
  apply (algebraic_range _).mp
  fin_cases k
  · exact ⟨a.1,rfl⟩
  · exact ⟨a.2,rfl⟩

theorem table (h : Coefficients machine e A) (ht : Isolates.Valid machine e m T)
    (s : Bool) (k : Fin 2) :
    exceptional s 0 (read T) m k = exceptional s 0 A m k := by
  ext j
  rw [exceptional_coeff,exceptional_coeff]
  exact congrFun (raw_read h ht true s 0 m j le_rfl) k

def Cover (s : Bool) (e m : ℕ) (inv : Bool) (L : Labels) :=
  OrderAt e (true,s,0) m ∧ ∃ T b : ℕ, Isolates.Valid machine e m T ∧
    ((inv = true ∧ exceptional s 0 (read T) m 0 = 0 ∧
      test (m+1) (fun x => (exceptional s 0 (read T) m 1).eval x) (algebraicNames.val b) L) ∨
    (inv = false ∧ test (m+1) (fun x => (exceptional s 0 (read T) m 0).eval x)
      (algebraicNames.val b) L))

section
variable {α : Type} [Primcodable α] {t m j n b : α → ℕ} {w : α → Labels}

private theorem coeff (ht : Primrec t) (hm : Primrec m) (hj : Primrec j)
    (s : Bool) (k : Fin 2) :
    algebraicNames.Known (fun i => numerator s 0 (read (t i)) (m i,j i) k) := by
  obtain ⟨u,hu⟩ := algebraicNames.rat 0
  rw [Rat.cast_zero] at hu
  rw [← hu]
  exact numerator_known (.const s) (.const u) ht hm hj k

private theorem known (ht : Primrec t) (hm : Primrec m) (hn : Primrec n)
    (s : Bool) (k : Fin 2) :
    algebraicNames.Known (fun i => (exceptional s 0 (read (t i)) (m i) k).eval (n i)) := by
  simp only [exceptional,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  apply Known.sum (Primrec.nat_add.comp hm (.const 2))
  exact (coeff (ht.comp .fst) (hm.comp .fst) .snd s k).mul
    ((Known.nat _ (hn.comp .fst)).pow .snd)

private theorem vanish (ht : Primrec t) (hm : Primrec m) (s : Bool) :
    REPred (fun i => exceptional s 0 (read (t i)) (m i) 0 = 0) := by
  simp only [exceptional_zero]
  apply enum_all (Primrec.nat_add.comp hm (.const 2))
  exact (coeff (ht.comp .fst) (hm.comp .fst) .snd s 0).eq_re (Known.zero _)

private theorem list_re (ht : Primrec t) (hm : Primrec m) (hb : Primrec b) (hw : Primrec w)
    (s : Bool) (k : Fin 2) :
    REPred (fun i => test (m i+1) (fun x => (exceptional s 0 (read (t i)) (m i) k).eval x)
      (algebraicNames.val (b i)) (w i)) := by
  have hu := Primrec.succ.comp hm
  apply both (Primrec.nat_le.comp (Primrec.list_length.comp hw) hu).computablePred.to_re
  apply both ((Known.code _ hb).ne_re (Known.zero _))
  apply enum_all (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) hu))
  apply ((known (ht.comp .fst) (hm.comp .fst) .snd s k).pow (.const 2)).eq_re
  apply ((Known.code _ (hb.comp .fst)).pow (.const 2)).mul
  apply Known.listProd (0,0) (hw.comp .fst)
  exact (((Known.nat _ (Primrec.snd.comp .fst)).sub
    (Known.code _ (Primrec.fst.comp .snd))).pow (.const 2)).add
      ((Known.code _ (Primrec.snd.comp .snd)).pow (.const 2))

theorem cover_re {e : α → ℕ} {inv : α → Bool} (he : Primrec e) (hm : Primrec m)
    (hi : Primrec inv) (hw : Primrec w) (s : Bool) :
    REPred (fun x => Cover s (e x) (m x) (inv x) (w x)) := by
  unfold Cover
  apply both (Euler.pre orderAt_re (he.pair ((Primrec.const (true,s,0)).pair hm)))
  apply enum_exists
  apply enum_exists
  have hp := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have ht := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  apply both (table_re machine_re (he.comp hp) (hm.comp hp) ht)
  apply either
  · exact both (Primrec.eq.comp (hi.comp hp) (.const true)).computablePred.to_re
      (both (vanish ht (hm.comp hp) s) (list_re ht (hm.comp hp) .snd (hw.comp hp) s 1))
  exact both (Primrec.eq.comp (hi.comp hp) (.const false)).computablePred.to_re
    (list_re ht (hm.comp hp) .snd (hw.comp hp) s 0)

end

theorem cover_exists (h : Coefficients machine e A) (hne : A ≠ 0) (s : Bool) :
    ∃ m inv L, Cover s e m inv L := by
  obtain ⟨m,hm⟩ := leading_exists (raw_ne_zero (a := true) (s := s) (c := 0) hne)
  change Leading m (numerator s 0 A) at hm
  have ho : OrderAt e (true,s,0) m :=
    (orderAt_iff h _ _).mpr (hm.new_center _)
  obtain ⟨T,ht⟩ := table_exists h m
  by_cases hinv : exceptional s 0 A m 0 = 0
  · have hk : exceptional s 0 A m 1 ≠ 0 := by
      obtain ⟨k,hk⟩ := hm.some_exceptional
      rcases (show k = 0 ∨ k = 1 by fin_cases k <;> decide) with rfl|rfl
      · exact (hk hinv).elim
      exact hk
    obtain ⟨b,L,hb⟩ := exists_test hk (exceptional_degree ..) (algebraic h _ _ _)
    refine ⟨m,true,L,ho,T,b,ht,Or.inl ⟨rfl,?_,?_⟩⟩
    · rwa [table h ht]
    · rw [table h ht]
      exact hb
  obtain ⟨b,L,hb⟩ := exists_test hinv (exceptional_degree ..) (algebraic h _ _ _)
  refine ⟨m,false,L,ho,T,b,ht,Or.inr ⟨rfl,?_⟩⟩
  rw [table h ht]
  exact hb

private theorem tested {b : ℝ} {k : Fin 2}
    (ht : test (m+1) (fun x => (exceptional s 0 A m k).eval x) b L) (v : ℝ) :
    numerator s v A (m,0) k = 0 ↔
      ∃ r ∈ L, v = algebraicNames.val r.1 ∧ algebraicNames.val r.2 = 0 := by
  have hu := ht.roots (exceptional_degree ..) v
  rw [exceptional_eval,add_zero] at hu
  exact hu

/-- The list contains real roots at exactly the entries whose imaginary
coordinate is zero. The Boolean flag separates the two geometric cases. -/
theorem Cover.spec {inv : Bool} (h : Cover s e m inv L) (ha : Coefficients machine e A) :
    (∀ t, Leading m (numerator s t A)) ∧ L.length ≤ m+1 ∧
    (inv = true ↔ ∀ t, numerator s t A (m,0) 0 = 0) ∧
    ∀ v, (if inv then numerator s v A (m,0) = 0 else numerator s v A (m,0) 0 = 0) ↔
      ∃ r ∈ L, v = algebraicNames.val r.1 ∧ algebraicNames.val r.2 = 0 := by
  obtain ⟨ho,T,b,ht,hh⟩ := h
  have hm : Leading m (numerator s (algebraicNames.val 0) A) :=
    (orderAt_iff ha _ _).mp ho
  refine ⟨hm.new_center,?_⟩
  rcases hh with ⟨rfl,hz,hb⟩|⟨rfl,hb⟩
  · rw [table ha ht] at hb hz
    have hi := (exceptional_identical ..).mp hz
    refine ⟨hb.1,iff_of_true rfl hi,fun v => ?_⟩
    rw [ite_eq_left rfl,← tested hb v]
    refine ⟨fun hv => congrFun hv 1,fun hv => ?_⟩
    funext k
    fin_cases k
    · exact hi v
    · exact hv
  rw [table ha ht] at hb
  have hs : ¬∀ t, numerator s t A (m,0) 0 = 0 := by
    intro hs
    obtain ⟨x,_,hx⟩ := (Set.infinite_univ (α := ℝ)).exists_notMem_finite
      (L.finite_toSet.image (fun r => algebraicNames.val r.1))
    obtain ⟨r,hr,he,_⟩ := (tested hb x).mp (hs x)
    exact hx ⟨r,hr,he.symm⟩
  exact ⟨hb.1,iff_of_false (by decide) hs,tested hb⟩

open Filter Topology in
theorem Cover.local_spec {inv : Bool} (h : Cover s e m inv L) (ha : Coefficients machine e A)
    {c : ℝ} {G : Pt → Pt}
    (hs : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term (divide m (numerator s c A)) z) (G z)) :
    (inv = true ↔ ∀ᶠ v in 𝓝 (0:ℝ), G ![0,v] 0 = 0) ∧
    ∀ᶠ v in 𝓝 (0:ℝ), (if inv then G ![0,v] = 0 else G ![0,v] 0 = 0) ↔
      ∃ r ∈ L, v+c = algebraicNames.val r.1 ∧ algebraicNames.val r.2 = 0 := by
  obtain ⟨_,_,hi,hc⟩ := h.spec ha
  have hv := axis_near hs
  refine ⟨⟨fun hh => ?_,fun hh => ?_⟩,?_⟩
  · filter_upwards [hv] with v hv
    rw [hv,hi.mp hh]
  · by_contra hnot
    have hn : exceptional s c A m 0 ≠ 0 :=
      (exceptional_identical ..).not.mpr (hi.not.mp hnot)
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hv.and hh)
    obtain ⟨x,hx,hx'⟩ := (Set.Ioo_infinite (hab.1.trans hab.2)).exists_notMem_finite
      (Polynomial.finite_setOfPred_isRoot hn)
    obtain ⟨he,hg⟩ := hsub hx
    exact hx' (show (exceptional s c A m 0).eval x = 0 by rw [exceptional_eval,← he,hg])
  · filter_upwards [hv] with v hv
    rw [hv]
    exact hc _

end Plane.BlowupJet.Axis
