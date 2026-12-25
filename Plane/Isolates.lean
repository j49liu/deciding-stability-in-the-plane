import Plane.MeshRE
import Plane.NetPoints

/-!
# Isolation from exact Taylor coefficients

A degree N Taylor polynomial that dominates ‖z‖^N near the origin
certifies isolation. The search never needs a numerical estimate on the
tail. Analyticity gives a higher-order error on some neighborhood.

The general upper bound is conditional on two separate inputs. The
isolated-zero Łojasiewicz inequality supplies existence of a successful
degree. A real closed field decision procedure tests the finite polynomials.
Neither input is needed for soundness of an individual certificate.
-/

noncomputable section
namespace Plane.Isolates
open Euler.Net Metric Filter Topology Finset

def Isolated (F : Pt → Pt) : Prop :=
  F 0 = 0 ∧ ∃ r : ℝ, 0 < r ∧ ∀ z : Pt, ‖z‖ < r → F z = 0 → z = 0

def Lower (F : Pt → Pt) (N : ℕ) (c : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ z : Pt, 0 < ‖z‖ → ‖z‖ < r → c*‖z‖^N ≤ ‖F z‖

def Growth (F : Pt → Pt) := ∃ m : ℕ, ∃ c : ℝ, 0 < c ∧ Lower F m c

/-- Only the isolated-zero instance of the analytic inequality is needed. -/
def Lojasiewicz : Prop :=
  ∀ F : Pt → Pt, AnalyticAt ℝ F 0 → Isolated F → Growth F

abbrev Series := FormalMultilinearSeries ℝ Pt Pt

variable {F : Pt → Pt} {p : Series}

theorem small_tail (hf : HasFPowerSeriesAt F p 0) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Pt, ‖z‖ < r →
      ‖F z - p.partialSum (n+1) z‖ ≤ ‖z‖^n / 2 := by
  obtain ⟨C,hC,h⟩ := (hf.isBigO_sub_partialSum_pow (n+1)).exists_pos
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp h.bound
  refine ⟨min r (1/(2*C)),lt_min hr (by positivity),fun z hz => ?_⟩
  have hu := he (show dist z 0 < r by rw [dist_zero_right]; exact (lt_min_iff.mp hz).1)
  rw [zero_add,Real.norm_of_nonneg (by positivity),pow_succ] at hu
  have hc := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp (lt_min_iff.mp hz).2
  linarith [mul_le_mul_of_nonneg_right hc.le (show 0 ≤ ‖z‖^n by positivity)]

theorem sound (hf : HasFPowerSeriesAt F p 0) (hz : F 0 = 0) {n : ℕ}
    (h : Lower (p.partialSum (n+1)) n 1) : Isolated F := by
  obtain ⟨r,hr,he⟩ := small_tail hf n
  obtain ⟨s,hs,hp⟩ := h
  refine ⟨hz,min r s,lt_min hr hs,fun z hz' hzero => ?_⟩
  by_contra hn
  have hpos := norm_pos_iff.mpr hn
  have h₁ := he z (lt_min_iff.mp hz').1
  rw [hzero,zero_sub,norm_neg] at h₁
  linarith [hp z hpos (lt_min_iff.mp hz').2,pow_pos hpos n]

theorem complete (hf : HasFPowerSeriesAt F p 0) (hg : Growth F) :
    ∃ n, Lower (p.partialSum (n+1)) n 1 := by
  obtain ⟨m,c,hc,s,hs,hg⟩ := hg
  obtain ⟨r,hr,he⟩ := small_tail hf (m+1)
  refine ⟨m+1,min (min r s) (c/2),lt_min (lt_min hr hs) (half_pos hc),fun z hz hu => ?_⟩
  obtain ⟨⟨hr',hs'⟩,hc'⟩ := (and_congr_left' lt_min_iff).mp (lt_min_iff.mp hu)
  have htail := he z hr'
  rw [pow_succ] at htail ⊢
  linarith [hg z hz hs',norm_le_norm_sub_add (F z) (p.partialSum (m+1+1) z),
    mul_lt_mul_of_pos_left hc' (pow_pos hz m),mul_pos (pow_pos hz m) hz]


/-- An exact coefficient is a pair of scalar codes. The decoder can
use any effective presentation for which the finite test below is available. -/
abbrev Coeff := ℕ × ℕ
abbrev Table := ℕ
abbrev Read := ℕ → ℝ
abbrev Graph := ℕ → ℕ → ℕ → Coeff → Prop

def row (t : Table) := (Encodable.decode (α := List Coeff) t).getD []

def atIndex (t : Table) (k i : ℕ) : Coeff := (row t).getD (Nat.pair k i) (0,0)

theorem at_pr : Primrec (fun z : Table × ℕ × ℕ => atIndex z.1 z.2.1 z.2.2) := by
  have hr : Primrec row := Primrec.option_getD.comp .decode (.const [])
  exact (Primrec.list_getD (0,0)).comp (hr.comp .fst)
    (Primrec₂.natPair.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

def homogeneous (v : Read) (q : ℕ → Coeff) (k : ℕ) (z : Pt) : Pt :=
  ∑ i ∈ range (k+1), (z 0 ^ i * z 1 ^ (k-i)) • ![v (q i).1,v (q i).2]

def polynomial (v : Read) (n : ℕ) (t : Table) (z : Pt) : Pt :=
  ∑ k ∈ range (n+1), homogeneous v (atIndex t k) k z

/-- The sole finite test. Written out, the quantifiers are an existential
radius followed by two universal real coordinates. All powers are natural
and the norm on the plane is the maximum of two absolute values. -/
def RCF (v : Read) : Prop :=
  ComputablePred (fun z : ℕ × Table => Lower (polynomial v z.1 z.2) z.1 1)

/-- The graph may be partial on indices outside the promise. Its two
multi-index arguments are the exponents of x and y respectively. -/
def Enumerable (g : Graph) : Prop :=
  REPred (fun z : ℕ × ℕ × ℕ × Coeff => g z.1 z.2.1 z.2.2.1 z.2.2.2)

structure Program (v : Read) (g : Graph) (e : ℕ) (F : Pt → Pt) (p : Series) : Prop where
  zero : F 0 = 0
  expansion : HasFPowerSeriesAt F p 0
  total : ∀ i j, ∃ a, g e i j a
  exact : ∀ k (q : ℕ → Coeff), (∀ i < k+1, g e i (k-i) (q i)) →
    ∀ z, p k (fun _ => z) = homogeneous v q k z

def Valid (g : Graph) (e n : ℕ) (t : Table) :=
  ∀ k < n+1, ∀ i < k+1, g e i (k-i) (atIndex t k i)

variable {v : Read} {g : Graph} {e : ℕ}

theorem Program.obtain_table (h : Program v g e F p) (n : ℕ) : ∃ t, Valid g e n t := by
  choose q hq using h.total
  let t : List Coeff := List.ofFn fun j : Fin ((n+1)^2) =>
    q j.val.unpair.2 (j.val.unpair.1 - j.val.unpair.2)
  refine ⟨Encodable.encode t,fun k hk i hi => ?_⟩
  have hlt : Nat.pair k i < (n+1)^2 := (Nat.pair_lt_max_add_one_sq k i).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le (by omega) (by omega))) 2)
  have hh : atIndex (Encodable.encode t) k i = q i (k-i) := by
    simp only [atIndex,row,Encodable.encodek,t,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left hlt,
      Option.getD_some,Nat.unpair_pair]
  rw [hh]
  exact hq _ _

theorem Program.eval_table (h : Program v g e F p) {n : ℕ} {t : Table} (ht : Valid g e n t) :
    polynomial v n t = p.partialSum (n+1) := by
  funext z
  exact sum_congr rfl (fun k hk => (h.exact k _ (ht k (mem_range.mp hk)) z).symm)


def Accept (v : Read) (g : Graph) (e : ℕ) :=
  ∃ n t, Valid g e n t ∧ Lower (polynomial v n t) n 1

theorem Program.accept_iff (h : Program v g e F p) : Accept v g e ↔ Growth F := by
  constructor
  · rintro ⟨n,t,ht,hl⟩
    rw [h.eval_table ht] at hl
    obtain ⟨s,hs,hs'⟩ := hl
    obtain ⟨r,hr,hr'⟩ := small_tail h.expansion n
    refine ⟨n,1/2,by norm_num,min r s,lt_min hr hs,fun z hz hz' => ?_⟩
    linarith [hs' z hz (lt_min_iff.mp hz').2,hr' z (lt_min_iff.mp hz').1,
      norm_le_norm_add_norm_sub (F z) (p.partialSum (n+1) z)]
  · intro hg
    obtain ⟨n,hn⟩ := complete h.expansion hg
    obtain ⟨t,ht⟩ := h.obtain_table n
    exact ⟨n,t,ht,by rwa [h.eval_table ht]⟩

theorem Program.isolated (h : Program v g e F p) (ha : Accept v g e) : Isolated F := by
  obtain ⟨_,_,ht,hl⟩ := ha
  rw [h.eval_table ht] at hl
  exact sound h.expansion h.zero hl

open Euler

private theorem valid_re (hg : Enumerable g) :
    REPred (fun z : ℕ × ℕ × Table => Valid g z.1 z.2.1 z.2.2) := by
  refine enum_all (P := fun z : ℕ × ℕ × Table => fun k =>
    ∀ i < k+1, g z.1 i (k-i) (atIndex z.2.2 k i))
    (Primrec.succ.comp (Primrec.fst.comp .snd)) ?_
  refine enum_all (P := fun z : (ℕ × ℕ × Table) × ℕ => fun i =>
    g z.1.1 i (z.2-i) (atIndex z.1.2.2 z.2 i)) (Primrec.succ.comp .snd) ?_
  have hx := Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ × Table) × ℕ) (β := ℕ))
  have he := Primrec.fst.comp hx
  have ht := Primrec.snd.comp (Primrec.snd.comp hx)
  have hk := Primrec.snd.comp (Primrec.fst (α := (ℕ × ℕ × Table) × ℕ) (β := ℕ))
  have hq := at_pr.comp (ht.pair (hk.pair .snd))
  let selector (z : ((ℕ × ℕ × Table) × ℕ) × ℕ) :=
    (z.1.1.1,z.2,z.1.2-z.2,atIndex z.1.1.2.2 z.1.2 z.2)
  have hs : Primrec selector :=
    he.pair (Primrec.snd.pair ((Primrec.nat_sub.comp hk .snd).pair hq))
  unfold Enumerable at hg
  have h := Euler.pre hg hs
  exact h

theorem accept_re (hr : RCF v) (hg : Enumerable g) : REPred (Accept v g) := by
  let P (e : ℕ) (w : ℕ × Table) :=
    Valid g e w.1 w.2 ∧ Lower (polynomial v w.1 w.2) w.1 1
  apply (enum_exists (P := P) ?_).of_eq
  · intro e
    simp only [Accept,P,Prod.exists]
  unfold RCF at hr
  refine both ?_ (Euler.pre (P := fun z : ℕ × Table => Lower (polynomial v z.1 z.2) z.1 1)
    hr.to_re .snd)
  exact valid_re hg

/-- Conditional isolation upper bound on the full promise domain. -/
theorem isolation_upper (hl : Lojasiewicz) (hr : RCF v) (hg : Enumerable g)
    {D : ℕ → Prop} {X : ℕ → Pt → Pt} (h : ∀ e, D e → ∃ p, Program v g e (X e) p) :
    Upper REPred D (fun e => Isolated (X e)) := by
  refine ⟨Accept v g,accept_re hr hg,fun e he => ?_⟩
  obtain ⟨p,hp⟩ := h e he
  exact ⟨hp.isolated,fun hi => hp.accept_iff.mpr (hl _ hp.expansion.analyticAt hi)⟩

end Plane.Isolates
