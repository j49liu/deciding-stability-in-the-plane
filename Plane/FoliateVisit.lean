import Plane.FoliateValid
import Plane.FoliateTerminalRE

/-!
# Correctness of chart transitions in the signed search

The child inherits the old branch label only at a corner. The parity
of the exceptional order and the sign of the new normal coordinate
determine how the stored time direction changes.
-/
noncomputable section
namespace Plane.Foliate
open Euler Euler.Net AlgebraicSeries BlowupJet
open Resolve (Jet)
open Focal.Exact (algebraicNames)
open Eigen (Input ChildInput)

private theorem select_bit {α : Type} [Primcodable α] {f : α → Bool}
    (hf : Primrec f) {P : Bool → α → Prop} (hp : ∀ b, REPred (P b)) :
    REPred (fun x => P (f x) x) := by
  have he (b : Bool) := both (Primrec.eq.comp hf (.const b)).computablePred.to_re (hp b)
  apply (either (he false) (he true)).of_eq
  intro x
  cases f x <;> simp

private theorem pack_re {Y : Bool → Bool → Bool → Input → Prop}
    (hy : ∀ r i j, REPred (Y r i j)) :
    REPred (fun p : State => Y p.2.1 p.2.2.1 p.2.2.2 p.1) := by
  have hs := Primrec.snd (α := Input) (β := Bool × Bool × Bool)
  have ht := Primrec.snd.comp hs
  apply select_bit (P := fun r p => Y r p.2.2.1 p.2.2.2 p.1) (Primrec.fst.comp hs)
  intro r
  apply select_bit (P := fun i p => Y r i p.2.2.2 p.1) (Primrec.fst.comp ht)
  intro i
  apply select_bit (P := fun j p => Y r i j p.1) (Primrec.snd.comp ht)
  intro j
  exact Euler.pre (hy r i j) .fst

theorem Endpoint.pack (z : Bool) : ∃ Z, REPred Z ∧ Endpoint z Z := by
  choose Y N hy hn h using endpoint_re
  cases z
  · refine ⟨_,pack_re hn,?_⟩
    intro e A F he hf ha b x y r i j hx hv ht
    exact (h r i j he hf ha b x y hx hv ht).2
  · refine ⟨_,pack_re hy,?_⟩
    intro e A F he hf ha b x y r i j hx hv ht
    exact (h r i j he hf ha b x y hx hv ht).1

theorem turn_sign (r s u : Bool) (m : ℕ) :
    sign (turn r s u m) = sign r * orientation s u m := by
  have hx (a b : Bool) : sign (xor a b) = sign a * sign b := by
    cases a <;> cases b <;> norm_num [sign]
  rw [turn,hx,hx,orientation,← mul_assoc]
  congr 1
  cases u
  · simp [sign]
  by_cases he : (m+1)%2 = 0
  · simp [sign,he,(Nat.even_iff.mpr he).neg_one_pow]
  · have ho := Nat.not_even_iff_odd.mp (Nat.even_iff.not.mpr he)
    simp [sign,he,ho.neg_one_pow]

variable {z b x y s : Bool} {Y : State → Prop} {n e k m : ℕ} {A : Jet} {F G : Pt → Pt}

theorem Valid.query_iff {p : ChildInput} (h : Valid z n Y)
    (he : Coefficients machine p.2.2.1 A) (ha : Alone F) (ho : Decision.Old s p A)
    (hs : Step A F s (algebraicNames.val p.2.2.2) m G)
    (hb : b = true ↔ Eigen.Corner p)
    (hl : Level n (child A s (algebraicNames.val p.2.2.2) m) G b) (r u v : Bool) :
    queryChild Y p s u r v ↔
      answer z (Incoming G (sign r * orientation s u m) (region b u v)) := by
  have hm : Leading m (stepRaw (Eigen.step s p) A) := hs.leading
  have hc := next_coeff he hm
  have hk : b = true → (p.2.1 = true ↔ Inv (child A s (algebraicNames.val p.2.2.2) m) true) := by
    intro h0
    obtain ⟨h0,hz⟩ := hb.mp h0
    have hv := hs.leading
    rw [hz] at hv ⊢
    exact (ho h0).trans (retained_inv_iff hv).symm
  have ht (x : Bool) (hx : Eigen.New s p.2.2.1 x) :
      Y ((b,x,p.2.1,Eigen.child s p),turn r s u m,u,v) ↔
      answer z (Incoming G (sign r * orientation s u m) (region b u v)) := by
    rw [← turn_sign]
    exact h hc hs.expansion (hs.alone ha) b x p.2.1 _ u v
      (Decision.new_spec (p := p) hx he hs.leading) hk hl
  constructor
  · rintro ⟨l,hl',b',x,hb',hx,hy⟩
    obtain rfl : l = m := ((orderAt_iff he _ _).mp hl').unique hm
    obtain rfl : b' = b := Bool.eq_iff_iff.mpr (hb'.trans hb.symm)
    exact (ht x hx).mp hy
  · intro hq
    obtain ⟨l,x,w,hw⟩ := Axis.cover_exists he (leading_nontrivial hs.leading) s
    exact ⟨_,(orderAt_iff he _ _).mpr hm,b,x,hb,⟨l,w,hw⟩,(ht x ⟨l,w,hw⟩).mpr hq⟩

theorem Valid.visit_iff (h : Valid z n Y) (he : Coefficients machine e A) (ha : Alone F)
    (hx : x = true ↔ Inv A false) (hy : b = true → (y = true ↔ Inv A true))
    (hs : Step A F s (algebraicNames.val k) m G)
    (hc : s = true → algebraicNames.val k = 0)
    (hl : Level n (child A s (algebraicNames.val k) m) G (old b s (algebraicNames.val k)))
    (r i j u : Bool) :
    visit Y ((b,x,y,e),r,i,j) s k u ↔ answer z (Incoming G (sign r * orientation s u m)
      (region (old b s (algebraicNames.val k)) u (retained i j s u))) := by
  cases s
  · exact h.query_iff (s := false) (p := (b,y,e,k)) he ha hy hs (by simp [old,Eigen.Corner])
      hl r u (retained i j false u)
  · exact h.query_iff (s := true) (p := (true,x,e,k)) he ha (fun _ => hx) hs
      (by simp [old,Eigen.Corner,hc rfl]) hl r u (retained i j true u)

theorem Valid.root_iff (h : Valid z n Y) (he : Coefficients machine e A) (ha : Alone F)
    (hs : Step A F s (algebraicNames.val k) m G)
    (hl : Level n (child A s (algebraicNames.val k) m) G false) (u : Bool) :
    visitRoot Y e s k u ↔ answer z (Incoming G (orientation s u m) (region false u false)) := by
  have hv := h.query_iff (p := (false,false,e,k)) he ha (by simp [Decision.Old]) hs
    (by simp [Eigen.Corner]) hl false u false
  simpa only [visitRoot,show sign false = 1 from rfl,one_mul] using hv

end Plane.Foliate
