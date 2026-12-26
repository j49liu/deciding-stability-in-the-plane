import Plane.FoliateLiftComplement
import Plane.FoliateCodeRE
import Plane.FoliateSign
import Plane.FoliateDecision

/-!
# Effective arrival tests at a terminal point

At a regular point only the constant coefficient is needed. At a
singularity we search for the first nonzero coefficient on each
invariant axis or on the implicit graph. Each negative answer has a
finite certificate with the opposite sign.
-/
noncomputable section
namespace Plane.Foliate
open Euler Euler.Net AlgebraicSeries BlowupJet
open Resolve (Jet Expansion)
open Focal.Exact (algebraicNames Known algebraic_range)
open Isolates (Coeff Valid)

namespace Endpoint
variable {A : Jet} {F : Pt → Pt} {e n T : ℕ} {i j b s : Bool} {x t : ℝ}

theorem graph_iff (he : Coefficients machine e A) (hf : Expansion A F) (ha : Alone F)
    (hz : F 0 = 0) (hy : A (0,1) 1 ≠ 0) (ht : t ≠ 0) :
    Curve.Search machine e (sign i) t ↔ GraphSign F (sign i) t := by
  rw [Curve.search_iff he hy (Curve.sign_algebraic i)]
  constructor
  · intro h
    by_cases hp : GraphSign F (sign i) t
    · exact hp
    obtain ⟨ψ,hψ,h0,hg,_⟩ := (graph_sign_neg hf ha hz hy ht).mp hp
    exact ⟨ψ,hψ,h0,hg,(Sign.graph_sign hf hψ h0 hg hy (sign_ne i) ht).mpr h⟩
  · rintro ⟨ψ,hψ,h0,hg,hp⟩
    exact (Sign.graph_sign hf hψ h0 hg hy (sign_ne i) ht).mp hp

theorem constant {α : Type} [Primcodable α] (ht : IsAlgebraic ℚ t) :
    algebraicNames.Known (fun _ : α => t) := by
  obtain ⟨r,hr⟩ := (algebraic_range _).mpr ht
  exact ⟨_,.const r,fun _ => hr⟩

def Axis (s : Bool) (x t : ℝ) (e : ℕ) :=
  ∃ n T, Valid machine e n T ∧
    (∀ k < n, read T (idx s k) (second s) = 0) ∧
    0 < t * x ^ n * read T (idx s n) (second s)

theorem axis_iff (he : Coefficients machine e A) :
    Axis s x t e ↔ AxisSign A s x t := by
  have hr {n T : ℕ} (hv : Valid machine e n T) (k : ℕ) (hk : k ≤ n) :
      read T (idx s k) = A (idx s k) :=
    read_eq he hv _ (by cases s <;> simpa [idx] using hk)
  constructor
  · rintro ⟨n,T,hv,hl,hh⟩
    refine ⟨n,fun k hk => ?_,by rwa [← hr hv n le_rfl]⟩
    rw [← hr hv k hk.le,hl k hk]
  · rintro ⟨n,hl,hh⟩
    obtain ⟨T,hv⟩ := table_exists he n
    refine ⟨n,T,hv,fun k hk => ?_,by rwa [hr hv n le_rfl]⟩
    rw [hr hv k hk.le,hl k hk]

theorem axis_re (s : Bool) (hx : IsAlgebraic ℚ x) (ht : IsAlgebraic ℚ t) :
    REPred (Axis s x t) := by
  have hp {α : Type} [Primcodable α] {k : α → ℕ} (hk : Primrec k) :
      Primrec (fun i => idx s (k i)) := by
    cases s
    · exact (Primrec.const 0).pair hk
    · exact hk.pair (.const 0)
  unfold Axis
  apply enum_exists
  apply enum_exists
  have hn := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
  apply both (table_re machine_re (Primrec.fst.comp .fst) hn .snd)
  apply both
  · apply enum_all hn
    exact (read_known (Primrec.snd.comp .fst) (hp .snd) (second s)).eq_re (Known.zero _)
  exact (Known.zero _).lt_re (((constant ht).mul ((constant hx).pow hn)).mul
    (read_known .snd (hp hn) (second s)))

def Pos (a : ℕ) (t : ℝ) (e : ℕ) :=
  query machine (fun y => 0 < t * vector y 0) e a 0

def Vanish (a e : ℕ) := query machine (fun y => vector y 0 = 0) e a 0

theorem pos_re (a : ℕ) (ht : IsAlgebraic ℚ t) : REPred (Pos a t) := by
  have hp := (Known.zero algebraicNames).lt_re
    ((constant ht).mul (Known.code _ (Primrec.fst (α := ℕ) (β := ℕ))))
  exact query_re machine_re hp .id (.const a) (.const 0)

theorem vanish_re (a : ℕ) : REPred (Vanish a) := by
  have hp := (Known.code algebraicNames (Primrec.fst (α := ℕ) (β := ℕ))).eq_re (Known.zero _)
  exact query_re machine_re hp .id (.const a) (.const 0)

theorem pos_iff (he : Coefficients machine e A) (a : ℕ) : Pos a t e ↔ 0 < t * A (a,0) 0 := by
  constructor
  · rintro ⟨y,hy,hp⟩
    rwa [← he.exactCoeff _ _ _ hy]
  · intro hp
    obtain ⟨y,hy⟩ := he.get a 0
    exact ⟨y,hy,by simpa only [he.exactCoeff _ _ _ hy] using hp⟩

theorem vanish_iff (he : Coefficients machine e A) (a : ℕ) : Vanish a e ↔ A (a,0) 0 = 0 := by
  constructor
  · rintro ⟨y,hy,hp⟩
    rwa [← he.exactCoeff _ _ _ hy]
  · intro hp
    obtain ⟨y,hy⟩ := he.get a 0
    exact ⟨y,hy,by simpa only [he.exactCoeff _ _ _ hy] using hp⟩


variable {r : ℝ}

def Single (r : ℝ) (i : Bool) (e : ℕ) :=
  Pos 1 (-r) e ∨ Vanish 1 e ∧ Curve.Search machine e (sign i) (-sign i * r)

theorem single_re (hr : IsAlgebraic ℚ r) (i : Bool) : REPred (Single r i) :=
  either (pos_re 1 hr.neg) (both (vanish_re 1)
    (Curve.search_re machine_re .id (constant (Curve.sign_algebraic i))
      (constant ((Curve.sign_algebraic i).neg.mul hr))))

theorem single_iff (he : Coefficients machine e A) (hf : Expansion A F) (ha : Alone F)
    (hz : F 0 = 0) (hd : Diagonal A) (hr : r ≠ 0) :
    Single r i e ↔ 0 < -r * A (1,0) 0 ∨
      A (1,0) 0 = 0 ∧ GraphSign F (sign i) (-sign i*r) := by
  rw [Single,pos_iff he,vanish_iff he]
  refine or_congr Iff.rfl (and_congr_right fun h0 => ?_)
  exact graph_iff he hf ha hz (hd.resolve_left (not_ne_iff.mpr h0))
    (mul_ne_zero (neg_ne_zero.mpr (sign_ne _)) hr)

theorem single_neg (he : Coefficients machine e A) (hf : Expansion A F) (ha : Alone F)
    (hz : F 0 = 0) (hd : Diagonal A) (hr : r ≠ 0) :
    Single (-r) i e ↔ ¬ Single r i e := by
  rw [single_iff he hf ha hz hd hr,single_iff he hf ha hz hd (neg_ne_zero.mpr hr)]
  by_cases h0 : A (1,0) 0 = 0
  · have hn := graph_sign_neg (i := i) hf ha hz (hd.resolve_left (not_ne_iff.mpr h0))
      (mul_ne_zero (neg_ne_zero.mpr (sign_ne i)) hr)
    simp only [h0,mul_zero,lt_self_iff_false,true_and,false_or,mul_neg]
    exact hn.symm
  · simp only [h0,false_and,or_false,neg_neg,neg_mul,neg_pos,not_lt]
    exact ⟨le_of_lt,fun h => h.lt_of_ne (mul_ne_zero hr h0).symm⟩

def Yes (r : ℝ) (i j b : Bool) (e : ℕ) :=
  if b then query machine Zero e 0 0 ∧ Axis true (sign i) (-sign i*r) e ∧
    Axis false (sign j) (-sign j*r) e
  else (query machine Zero e 0 0 ∧ Single r i e) ∨
    (query machine Nonzero e 0 0 ∧ Pos 0 (-sign i*r) e)

def No (r : ℝ) (i j b : Bool) (e : ℕ) :=
  if b then query machine Nonzero e 0 0 ∨
    (query machine Zero e 0 0 ∧
      (Axis true (sign i) (-(-sign i*r)) e ∨ Axis false (sign j) (-(-sign j*r)) e))
  else (query machine Zero e 0 0 ∧ Single (-r) i e) ∨
    (query machine Nonzero e 0 0 ∧ (Pos 0 (sign i*r) e ∨ Vanish 0 e))

theorem pair_re (hr : IsAlgebraic ℚ r) (i j b : Bool) :
    REPred (Yes r i j b) ∧ REPred (No r i j b) := by
  have hz := query_re machine_re zero_re (Primrec.id (α := ℕ)) (.const 0) (.const 0)
  have hn := query_re machine_re nonzero_re (Primrec.id (α := ℕ)) (.const 0) (.const 0)
  have hi := Curve.sign_algebraic i
  have hj := Curve.sign_algebraic j
  cases b
  · exact ⟨either (both hz (single_re hr i)) (both hn (pos_re 0 (hi.neg.mul hr))),
      either (both hz (single_re hr.neg i))
        (both hn (either (pos_re 0 (hi.mul hr)) (vanish_re 0)))⟩
  exact ⟨both hz (both (axis_re true hi (hi.neg.mul hr)) (axis_re false hj (hj.neg.mul hr))),
    either hn (both hz (either (axis_re true hi (hi.neg.mul hr).neg)
      (axis_re false hj (hj.neg.mul hr).neg)))⟩

theorem pair_spec (he : Coefficients machine e A) (hf : Expansion A F) (ha : Alone F)
    (hr : r ≠ 0) (ht : Terminal A b) :
    (Yes r i j b e ↔ Incoming F r (region b i j)) ∧
    (No r i j b e ↔ ¬ Incoming F r (region b i j)) := by
  rw [incoming_sign hf ha hr ht]
  simp only [Yes,No,SignTest,query_zero he,query_nonzero he,pos_iff he,vanish_iff he,axis_iff he]
  by_cases hz : A (0,0) = 0
  · have h0 := hf.center.trans hz
    cases b
    · have hd : Inv A false ∧ Diagonal A := by simpa [Terminal,hz] using ht
      simp only [hz,ite_false,ite_true,Bool.false_eq_true,not_true_eq_false,ne_eq,
        true_and,false_and,or_false]
      rw [single_neg he hf ha h0 hd.2 hr,single_iff he hf ha h0 hd.2 hr]
      exact ⟨Iff.rfl,Iff.rfl⟩
    · have hd : Inv A false ∧ Inv A true ∧ Diagonal A :=
        ht.2.resolve_left (not_ne_iff.mpr hz)
      have hi := axis_sign_neg hf ha hd.2.1 (sign_ne i)
        (mul_ne_zero (neg_ne_zero.mpr (sign_ne i)) hr)
      have hj := axis_sign_neg hf ha hd.1 (sign_ne j)
        (mul_ne_zero (neg_ne_zero.mpr (sign_ne j)) hr)
      simp only [hz,ite_true,ne_eq,not_true_eq_false,true_and,false_or,← hi,← hj]
      tauto
  · cases b
    · have hp : sign i * r * A (0,0) 0 = 0 ↔ A (0,0) 0 = 0 := by
        simp [mul_eq_zero,sign_ne,hr]
      simp only [hz,ite_false,ne_eq,not_false_eq_true,true_and,false_and,false_or,
        Bool.false_eq_true,neg_mul,neg_pos,not_lt,← mul_assoc]
      rw [le_iff_lt_or_eq,← hp,eq_comm]
    · simp [hz]

private theorem lift {P : Bool → ℕ → Prop} (h : ∀ b, REPred (P b)) :
    REPred (fun p : Eigen.Input => P p.1 p.2.2.2) := by
  have he (b : Bool) := both
    (Primrec.eq.comp (Primrec.fst (α := Bool) (β := Bool × Bool × ℕ)) (.const b)).computablePred.to_re
    (Euler.pre (h b) Decision.index)
  apply (either (he false) (he true)).of_eq
  rintro ⟨b,x,y,e⟩
  cases b <;> simp

end Endpoint

/-- Once the terminal condition holds, no further branch-invariance
queries are needed. The signs and the exact coefficient names suffice. -/
theorem endpoint_re (r i j : Bool) :
    ∃ Y N : Eigen.Input → Prop, REPred Y ∧ REPred N ∧
      ∀ {e A F}, Coefficients machine e A → Expansion A F → Alone F →
        ∀ (b x y : Bool), (x = true ↔ Inv A false) → (b = true → (y = true ↔ Inv A true)) →
          Terminal A b →
          (Y (b,x,y,e) ↔ Incoming F (sign r) (region b i j)) ∧
          (N (b,x,y,e) ↔ ¬ Incoming F (sign r) (region b i j)) := by
  have hp := Endpoint.pair_re (Curve.sign_algebraic r) i j
  refine ⟨_,_,Endpoint.lift (P := Endpoint.Yes (sign r) i j) (fun b => (hp b).1),
    Endpoint.lift (P := Endpoint.No (sign r) i j) (fun b => (hp b).2),?_⟩
  intro e A F he hf ha b x y _ _ ht
  exact Endpoint.pair_spec he hf ha (sign_ne r) ht

end Plane.Foliate
