import Plane.FoliateCodePowers
import Plane.BlowupJetUniversal

/-!
# Enumerating the finite sign certificates

A valid table of the input through total degree 2n suffices for the
square of indices used by the curve formula. No radius or tail estimate
enters this search.
-/
noncomputable section
namespace Plane.Foliate
open Finset AlgebraicSeries Euler BlowupJet
open Resolve (Jet)
open Isolates (Graph atIndex Valid)
open Focal.Exact (algebraicNames Known algebraic_range)

namespace Curve

variable {g : Graph} {A : Jet} {e n T u : ℕ} {s t : ℝ}

def Search (g : Graph) (e : ℕ) (s t : ℝ) :=
  ∃ n T u, Valid g e (n+n) T ∧ Powers u n ∧ Result (read T) s t u n

theorem value_read (he : Coefficients g e A) (hv : Valid g e (n+n) T)
    (k : Fin 2) {i : ℕ} (hi : i ≤ n) :
    value (read T) s u k i = value A s u k i := by
  unfold value
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hl hj
  rw [read_eq he hv (l,j) (by dsimp;omega)]

theorem result_read (he : Coefficients g e A) (hv : Valid g e (n+n) T) :
    Result (read T) s t u n ↔ Result A s t u n := by
  unfold Result
  rw [value_read he hv 0 le_rfl]
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact forall_congr' fun i => forall_congr' fun hi => by rw [value_read he hv 1 (by omega)]
  · exact forall_congr' fun i => forall_congr' fun hi => by rw [value_read he hv 0 hi.le]

theorem sound (he : Coefficients g e A) (h : Search g e s t) :
    ∃ n q, CurveTest A s t n q := by
  obtain ⟨n,T,u,hv,hu,h⟩ := h
  exact ⟨n,_,(hu.matches.result A s t).mp ((result_read he hv).mp h)⟩

theorem complete (he : Coefficients g e A) (hn : A (0,1) 1 ≠ 0)
    (hs : IsAlgebraic ℚ s) (h : ∃ n q, CurveTest A s t n q) : Search g e s t := by
  obtain ⟨n,q,hq⟩ := h
  obtain ⟨u,hu⟩ := matches_exists (forced he hn hs hq.1 hq.2.1)
  obtain ⟨T,hv⟩ := table_exists he (n+n)
  exact ⟨n,T,u,hv,hu.powers,(result_read he hv).mpr ((hu.result A s t).mpr hq)⟩

theorem search_iff (he : Coefficients g e A) (hn : A (0,1) 1 ≠ 0)
    (hs : IsAlgebraic ℚ s) : Search g e s t ↔ ∃ n q, CurveTest A s t n q :=
  ⟨sound he,complete he hn hs⟩

section
variable {α : Type} [Primcodable α] {e n u T i j : α → ℕ} {s t : α → ℝ}

theorem entry_known (hu : Primrec u) (hj : Primrec j) (hi : Primrec i) :
    algebraicNames.Known (fun x => entry (u x) (j x) (i x)) :=
  Known.code _ (Primrec.fst.comp (Isolates.at_pr.comp (hu.pair (hj.pair hi))))

theorem powers_re (hu : Primrec u) (hn : Primrec n) :
    REPred (fun x => Powers (u x) (n x)) := by
  unfold Powers
  apply both
  · apply enum_all (Primrec.succ.comp hn)
    exact (entry_known (hu.comp .fst) (.const 0) .snd).eq_re
      (Known.ite (Primrec.eq.comp .snd (.const 0)) (Known.one _) (Known.zero _))
  · apply enum_all (Primrec.succ.comp hn)
    apply enum_all (Primrec.succ.comp (hn.comp .fst))
    have hx : Primrec (fun p : (α × ℕ) × ℕ => u p.1.1) := hu.comp (Primrec.fst.comp .fst)
    have hj := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
    apply (entry_known hx (Primrec.succ.comp hj) .snd).eq_re
    apply Known.sum (Primrec.succ.comp .snd)
    exact (entry_known (hx.comp .fst) (hj.comp .fst) .snd).mul
      (entry_known (hx.comp .fst) (.const 1) (Primrec.nat_sub.comp (Primrec.snd.comp .fst) .snd))

theorem value_known (ht : Primrec T) (hs : algebraicNames.Known s) (hu : Primrec u)
    (k : Fin 2) (hi : Primrec i) :
    algebraicNames.Known (fun x => value (read (T x)) (s x) (u x) k (i x)) := by
  unfold value
  apply Known.sum (Primrec.succ.comp hi)
  apply Known.sum (Primrec.succ.comp (hi.comp .fst))
  have hx := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hl := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  exact (((hs.comp hx).pow hl).mul (read_known (ht.comp hx) (hl.pair .snd) k)).mul
    (entry_known (hu.comp hx) .snd (Primrec.nat_sub.comp (hi.comp hx) hl))

theorem result_re (hT : Primrec T) (hs : algebraicNames.Known s) (ht : algebraicNames.Known t)
    (hu : Primrec u) (hn : Primrec n) :
    REPred (fun x => Result (read (T x)) (s x) (t x) (u x) (n x)) := by
  unfold Result
  apply both ((entry_known hu (.const 1) (.const 0)).eq_re (Known.zero _))
  apply both
  · apply enum_all (Primrec.succ.comp hn)
    exact (value_known (hT.comp .fst) (hs.comp .fst) (hu.comp .fst) 1 .snd).eq_re (Known.zero _)
  apply both
  · apply enum_all hn
    exact (value_known (hT.comp .fst) (hs.comp .fst) (hu.comp .fst) 0 .snd).eq_re (Known.zero _)
  exact (Known.zero _).lt_re (ht.mul (value_known hT hs hu 0 hn))

theorem search_re (hg : Isolates.Enumerable g) (he : Primrec e)
    (hs : algebraicNames.Known s) (ht : algebraicNames.Known t) :
    REPred (fun x => Search g (e x) (s x) (t x)) := by
  unfold Search
  apply enum_exists
  apply enum_exists
  apply enum_exists
  have hp := Primrec.fst (α := (α × ℕ) × ℕ) (β := ℕ)
  have hr := Primrec.fst.comp hp
  have hx := Primrec.fst.comp hr
  have hn := Primrec.snd.comp hr
  have hT := Primrec.snd.comp hp
  apply both (table_re hg (he.comp hx) (Primrec.nat_add.comp hn hn) hT)
  exact both (powers_re .snd hn) (result_re hT (hs.comp hx) (ht.comp hx) .snd hn)

theorem sign_known {f : α → Bool} (hf : Primrec f) :
    algebraicNames.Known (fun x => sign (f x)) :=
  Known.ite (Primrec.eq.comp hf (.const true)) (Known.one _).neg (Known.one _)

end

theorem sign_algebraic (s : Bool) : IsAlgebraic ℚ (sign s) := by
  cases s
  · exact isAlgebraic_one
  · exact isAlgebraic_one.neg

end Curve

theorem curve_re {g : Graph} (hg : Isolates.Enumerable g) :
    ∃ R : ℕ × Bool × Bool → Prop, REPred R ∧
      ∀ {e A}, Coefficients g e A → A (0,1) 1 ≠ 0 →
        ∀ s t : Bool, R (e,s,t) ↔ ∃ n q, CurveTest A (sign s) (sign t) n q := by
  refine ⟨_,Curve.search_re hg (Primrec.fst (α := ℕ) (β := Bool × Bool))
    (Curve.sign_known (Primrec.fst.comp .snd)) (Curve.sign_known (Primrec.snd.comp .snd)),?_⟩
  intro e A he hn s t
  exact Curve.search_iff he hn (Curve.sign_algebraic s)

theorem machine_curve_re (s t : Bool) :
    REPred (fun e => Curve.Search machine e (sign s) (sign t)) :=
  Curve.search_re machine_re .id (Curve.sign_known (.const s)) (Curve.sign_known (.const t))

end Plane.Foliate
