import Plane.AlgebraicSeriesRational
import Plane.AlgebraicSeriesChoice

/-! # A point and compact bound oracle for the clipped germ -/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler Euler.Net ChooseRay Focal.Exact
open Isolates (atIndex)

variable {g : Isolates.Graph} {V : Selection}

def request (g : Isolates.Graph) (V : Selection) (e p i j : ℕ) :=
  ∃ w : ℕ × ℕ, V (e,w) ∧ ∃ T,
    Isolates.Valid g e (2*p*w.2) T ∧ NearJet (2*p*w.2) T w.1 i j p

def bound (V : Selection) (e M : ℕ) :=
  ∃ w : ℕ × ℕ, V (e,w) ∧ w.2 * (w.1+1) = M

private theorem table_re {α : Type} [Primcodable α] (hg : Isolates.Enumerable g)
    {e k t : α → ℕ} (he : Primrec e) (hk : Primrec k) (ht : Primrec t) :
    REPred (fun a => Isolates.Valid g (e a) (k a) (t a)) := by
  unfold Isolates.Valid
  apply enum_all (Primrec.succ.comp hk)
  apply enum_all (Primrec.succ.comp .snd)
  have hz : Primrec (fun a : (α × ℕ) × ℕ => a.1.1) := Primrec.fst.comp .fst
  have hi : Primrec (fun a : (α × ℕ) × ℕ => a.1.2) := Primrec.snd.comp .fst
  have hq := Isolates.at_pr.comp ((ht.comp hz).pair (hi.pair .snd))
  unfold Isolates.Enumerable at hg
  have hn := Euler.pre hg ((he.comp hz).pair (Primrec.snd.pair
    ((Primrec.nat_sub.comp hi .snd).pair hq)))
  exact hn

theorem request_re (hg : Isolates.Enumerable g) (hv : REPred V) :
    REPred (fun z : ℕ × ℕ × ℕ × ℕ => request g V z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold request
  apply enum_exists
  have hz := Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ × ℕ)
  have he := Primrec.fst.comp hz
  have hp := Primrec.fst.comp (Primrec.snd.comp hz)
  have hq := Primrec.snd.comp (Primrec.snd.comp hz)
  have hn := Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) hp)
    (Primrec.snd.comp .snd)
  have hs := Euler.pre hv (he.pair .snd)
  refine both hs ?_
  apply enum_exists
  have ht := Primrec.fst (α := (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) (β := ℕ)
  have hT := table_re hg (he.comp ht) (hn.comp ht) .snd
  have hr := nearJet_re (hn.comp ht) .snd (Primrec.fst.comp (Primrec.snd.comp ht))
    (Primrec.fst.comp (hq.comp ht)) (Primrec.snd.comp (hq.comp ht)) (hp.comp ht)
  exact both hT hr

theorem bound_re (hv : REPred V) :
    REPred (fun z : ℕ × ℕ × ℕ => bound V z.1 z.2.2) := by
  unfold bound
  apply enum_exists
  have hz := Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ × ℕ)
  have hs := Euler.pre hv ((Primrec.fst.comp hz).pair .snd)
  have hm := Primrec.snd.comp (Primrec.snd.comp hz)
  have he := Primrec.eq.comp (Primrec.nat_mul.comp (Primrec.snd.comp .snd)
    (Primrec.succ.comp (Primrec.fst.comp .snd))) hm
  exact both hs he.computablePred.to_re

def oracle (hg : Isolates.Enumerable g) (hv : REPred V) : Euler.Net.Oracle where
  value := request g V
  bound e _ M := bound V e M
  value_re := request_re hg hv
  bound_re := bound_re hv

variable {e d C p : ℕ} {A : Index → Pt} {F : Pt → Pt}

private theorem error (h : Ready g V e d C A F) (hp : 0 < p) (x : Pt) :
    ‖F (clip d x) - (series A).partialSum (2*p*C+1) (clip d x)‖ ≤ 1 / (2*(p:ℝ)) := by
  have hr := rad_pos d
  have hx := clip_le d x
  rw [rad_half] at hx
  have hl := hx.trans (half_le_self hr.le)
  refine (h.majorant.remainder hr hl (h.represents _ hl) _).trans ?_
  have hh : ‖clip d x‖ / rad d ≤ 1/2 := by
    rw [div_le_iff₀ hr]
    linarith
  have hn : 2 * (p:ℝ) * C ≤ 2^(2*p*C+1) := by
    exact_mod_cast (show 2*p*C ≤ 2^(2*p*C+1) from
      (Nat.le_succ _).trans (Nat.lt_two_pow_self (n := 2*p*C+1)).le)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) (Nat.cast_nonneg C)).trans ?_
  rw [one_div_pow,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  linarith

theorem Ready.accurate (h : Ready g V e d C A F) (hg : Isolates.Enumerable g)
    (hv : REPred V) : Accurate (oracle hg hv) e (F ∘ clip d) := by
  have hs := (h.picks d C).mpr ⟨rfl,rfl⟩
  constructor
  · exact fun _ => ⟨_,(d,C),hs,rfl⟩
  · rintro R _ ⟨⟨k,L⟩,hw,rfl⟩
    obtain ⟨rfl,rfl⟩ := (h.picks k L).mp hw
    exact h.majorant.bounds h.represents h.zero R
  · intro p hp i
    obtain ⟨T,hT⟩ := h.program.obtain_table (2*p*C)
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp dense
      (Isolates.polynomial algebraicNames.val (2*p*C) T (clip d (pt i)))
      (1/(2*(p:ℝ))) (by positivity)
    rw [dist_comm,dist_eq_norm,lt_div_iff₀ (by positivity)] at hj
    exact ⟨j,(d,C),hs,T,hT,hj⟩
  · rintro p hp i j ⟨⟨k,L⟩,hw,T,hT,hh⟩
    obtain ⟨rfl,rfl⟩ := (h.picks k L).mp hw
    change Isolates.Valid g e (2*p*L) T at hT
    change NearJet (2*p*L) T k i j p at hh
    rw [NearJet,h.program.eval_table hT] at hh
    have hu := (lt_div_iff₀ (by positivity : 0 < 2*(p:ℝ))).mpr hh
    have ht := error h hp (pt i)
    rw [norm_sub_rev] at ht
    refine (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add hu.le ht).trans_eq ?_)
    field_simp
    ring

end Plane.AlgebraicSeries
