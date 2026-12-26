import Plane.FoliateTree
import Plane.BlowupJetChild

/-!
# Deciding the terminal condition from the first jet and branch labels

The terminal test reads just the constant and linear coefficients.
After a blow-up the exceptional polynomial gives the new branch label.
At slope zero the inherited label is transported by the contact formula.
-/
noncomputable section
namespace Plane.Foliate
open Classical
open Euler Euler.Net AlgebraicSeries BlowupJet
open Focal.Exact (algebraicNames Known)
open Isolates (Graph Coeff)
open Resolve (Jet)
open Eigen (Input ChildInput)

namespace Decision

def Answers (g : Graph) (P : Input → Jet → Prop) :=
  ∃ Y N : Input → Prop, REPred Y ∧ REPred N ∧
    ∀ (p : Input) {A}, Coefficients g p.2.2.2 A → (Y p ↔ P p A) ∧ (N p ↔ ¬ P p A)

variable {g : Graph} {P Q : Input → Jet → Prop}

theorem Answers.and (hp : Answers g P) (hq : Answers g Q) :
    Answers g (fun p A => P p A ∧ Q p A) := by
  obtain ⟨Y,N,hy,hn,h⟩ := hp
  obtain ⟨U,V,hu,hv,k⟩ := hq
  refine ⟨_,_,both hy hu,either hn hv,?_⟩
  intro p A he
  rw [(h p he).1,(h p he).2,(k p he).1,(k p he).2]
  tauto

theorem Answers.or (hp : Answers g P) (hq : Answers g Q) :
    Answers g (fun p A => P p A ∨ Q p A) := by
  obtain ⟨Y,N,hy,hn,h⟩ := hp
  obtain ⟨U,V,hu,hv,k⟩ := hq
  refine ⟨_,_,either hy hu,both hn hv,?_⟩
  intro p A he
  rw [(h p he).1,(h p he).2,(k p he).1,(k p he).2]
  tauto

theorem bit {f : Input → Bool} (hf : Primrec f) (b : Bool) :
    Answers g (fun p _ => f p = b) := by
  refine ⟨_,_,(Primrec.eq.comp hf (.const b)).computablePred.to_re,
    (Primrec.eq.comp hf (.const (!b))).computablePred.to_re,?_⟩
  intro p A _
  cases b <;> cases h : f p <;> simp [h]

theorem index : Primrec (fun p : Input => p.2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp .snd)

theorem component (hg : Isolates.Enumerable g) (i j : ℕ) (k : Fin 2) :
    Answers g (fun _ A => A (i,j) k ≠ 0) := by
  have hv : Eigen.Value (fun y : Coeff => vector y k) := by
    fin_cases k
    · exact Known.code _ .fst
    · exact Known.code _ .snd
  refine ⟨_,_,query_re hg (Eigen.ne_re hv (Known.zero _)) index (.const i) (.const j),
    query_re hg (hv.eq_re (Known.zero _)) index (.const i) (.const j),?_⟩
  intro p A he
  simp only [not_ne_iff]
  obtain ⟨y,hy⟩ := he.get i j
  constructor
  · constructor
    · rintro ⟨z,hz,hz'⟩
      rwa [← he.exactCoeff _ _ _ hz]
    · exact fun hh => ⟨y,hy,by simpa only [he.exactCoeff _ _ _ hy] using hh⟩
  · constructor
    · rintro ⟨z,hz,hz'⟩
      rwa [← he.exactCoeff _ _ _ hz]
    · exact fun hh => ⟨y,hy,by simpa only [he.exactCoeff _ _ _ hy] using hh⟩

theorem regular (hg : Isolates.Enumerable g) : Answers g (fun _ A => A (0,0) ≠ 0) := by
  refine ⟨_,_,query_re hg nonzero_re index (.const 0) (.const 0),
    query_re hg zero_re index (.const 0) (.const 0),?_⟩
  intro p A he
  exact ⟨query_nonzero he _ _,(query_zero he _ _).trans not_not.symm⟩

def Stop (p : Input) (A : Jet) :=
  (p.1 = true ∧ (p.2.1 = true ∨ p.2.2.1 = true) ∧
    (A (0,0) ≠ 0 ∨ (p.2.1 = true ∧ p.2.2.1 = true ∧ Diagonal A))) ∨
  (p.1 = false ∧ (A (0,0) 0 ≠ 0 ∨ p.2.1 = true ∧ (A (0,0) ≠ 0 ∨ Diagonal A)))

theorem stop (hg : Isolates.Enumerable g) : Answers g Stop := by
  have hx := bit (g := g) (Primrec.fst.comp (Primrec.snd (α := Bool) (β := Bool × Bool × ℕ))) true
  have hy : Answers g (fun p _ => p.2.2.1 = true) :=
    bit (Primrec.fst.comp (Primrec.snd.comp .snd)) true
  have hd := (component hg 1 0 0).or (component hg 0 1 1)
  exact ((bit .fst true).and ((hx.or hy).and ((regular hg).or (hx.and (hy.and hd))))).or
    ((bit .fst false).and ((component hg 0 0 0).or (hx.and ((regular hg).or hd))))

end Decision

variable {g : Graph}

/-- The third bit can be arbitrary if there is no second branch. -/
theorem terminal_decision (hg : Isolates.Enumerable g) :
    ∃ Y N : Input → Prop, REPred Y ∧ REPred N ∧
      ∀ {e A}, Coefficients g e A →
        ∀ (b x y : Bool), (x = true ↔ Inv A false) → (b = true → (y = true ↔ Inv A true)) →
          (Y (b,x,y,e) ↔ Terminal A b) ∧ (N (b,x,y,e) ↔ ¬ Terminal A b) := by
  obtain ⟨Y,N,hy,hn,h⟩ := Decision.stop hg
  refine ⟨Y,N,hy,hn,?_⟩
  intro e A he b x y hx hy
  have ht := h (b,x,y,e) he
  cases b
  · simpa [Terminal,Decision.Stop,hx] using ht
  · simpa [Terminal,Decision.Stop,hx,hy rfl] using ht


namespace Decision

variable {p : ChildInput} {s : Bool} {A : Jet} {m : ℕ}

theorem new_spec {x : Bool} (hx : Eigen.New s p.2.2.1 x)
    (he : Coefficients machine p.2.2.1 A)
    (hm : Leading m (numerator s (algebraicNames.val p.2.2.2) A)) :
    x = true ↔ Inv (child A s (algebraicNames.val p.2.2.2) m) false := by
  obtain ⟨n,w,hw⟩ := hx
  obtain ⟨h,_,hi,_⟩ := hw.spec he
  obtain rfl := hm.unique (h _)
  rw [hi,← exceptional_identical s (algebraicNames.val p.2.2.2) A _ _]
  constructor
  · intro hz j
    change numerator s (algebraicNames.val p.2.2.2) A (0+m,j) 0 = 0
    rw [zero_add,← exceptional_coeff,hz,Polynomial.coeff_zero]
  · intro hz
    apply (exceptional_zero ..).mpr
    intro j _
    simpa [child,idx,first,divide] using hz j

def Old (s : Bool) (p : ChildInput) (A : Jet) :=
  p.1 = true → (p.2.1 = true ↔ Inv A (!s))

theorem check_spec {Y : Input → Prop} {Q : Jet → Bool → Prop}
    (hy : ∀ {e A}, Coefficients machine e A →
      ∀ b x y : Bool, (x = true ↔ Inv A false) → (b = true → (y = true ↔ Inv A true)) →
        (Y (b,x,y,e) ↔ Q A b))
    (he : Coefficients machine p.2.2.1 A) (ho : Old s p A)
    (hm : Leading m (numerator s (algebraicNames.val p.2.2.2) A)) :
    Eigen.check s Y p ↔ Q (child A s (algebraicNames.val p.2.2.2) m) (decide (Eigen.Corner p)) := by
  have hh : Leading m (stepRaw (Eigen.step s p) A) := hm
  have hc := next_coeff he hh
  have hk : decide (Eigen.Corner p) = true →
      (p.2.1 = true ↔ Inv (child A s (algebraicNames.val p.2.2.2) m) true) := by
    intro hb
    obtain ⟨hb,hz⟩ := of_decide_eq_true hb
    rw [hz] at hm ⊢
    exact (ho hb).trans (retained_inv_iff hm).symm
  have ht (x : Bool) (hx : Eigen.New s p.2.2.1 x) :
      Y (decide (Eigen.Corner p),x,p.2.1,Eigen.child s p) ↔
      Q (child A s (algebraicNames.val p.2.2.2) m) (decide (Eigen.Corner p)) :=
    hy hc _ _ _ (new_spec (p := p) hx he hm) hk
  constructor
  · rintro ⟨b,x,hb,hx,hy⟩
    have he : b = decide (Eigen.Corner p) := Bool.eq_iff_iff.mpr (hb.trans decide_eq_true_iff.symm)
    subst b
    exact (ht x hx).mp hy
  · intro hq
    have hne : A ≠ 0 := by
      rintro rfl
      obtain ⟨j,hj⟩ := hm.2
      apply hj
      funext k
      fin_cases k <;> simp [numerator,pull]
    obtain ⟨n,x,w,hw⟩ := Axis.cover_exists he hne s
    exact ⟨_,x,decide_eq_true_iff,⟨n,w,hw⟩,(ht x ⟨n,w,hw⟩).mpr hq⟩

end Decision

/-- The two input bits record presence and invariance of the parent
axis at slope zero. They may both be false for an initial blow-up. -/
theorem child_terminal (s : Bool) :
    ∃ Y N : ChildInput → Prop, REPred Y ∧ REPred N ∧
      ∀ {p : ChildInput} {A F m G}, Coefficients machine p.2.2.1 A → Decision.Old s p A →
        Step A F s (algebraicNames.val p.2.2.2) m G →
        (Y p ↔ Terminal (child A s (algebraicNames.val p.2.2.2) m) (decide (Eigen.Corner p))) ∧
        (N p ↔ ¬ Terminal (child A s (algebraicNames.val p.2.2.2) m) (decide (Eigen.Corner p))) := by
  obtain ⟨Y,N,hy,hn,h⟩ := terminal_decision machine_re
  refine ⟨Eigen.check s Y,Eigen.check s N,Eigen.check_re s hy,Eigen.check_re s hn,?_⟩
  intro p A F m G hp ho hs
  exact ⟨Decision.check_spec (Q := Terminal) (fun he b x y hx hv => (h he b x y hx hv).1)
      hp ho hs.leading,
    Decision.check_spec (Q := fun A b => ¬ Terminal A b) (fun he b x y hx hv =>
      (h he b x y hx hv).2) hp ho hs.leading⟩


/-- Transform precisely the branch labels used by the two charts of
the reduction tree. The vertical chart is needed only at center zero. -/
def request (s : Bool) (r : Input × ℕ) : ChildInput :=
  if s then (true,r.1.2.1,r.1.2.2.2,r.2) else (r.1.1,r.1.2.2.1,r.1.2.2.2,r.2)

theorem request_pr (s : Bool) : Primrec (request s) := by
  have ht := Primrec.snd.comp (Primrec.fst (α := Input) (β := ℕ))
  have he := (Decision.index.comp (Primrec.fst (α := Input) (β := ℕ))).pair .snd
  cases s
  · exact (Primrec.fst.comp .fst).pair ((Primrec.fst.comp (Primrec.snd.comp ht)).pair he)
  · exact (Primrec.const true).pair ((Primrec.fst.comp ht).pair he)

theorem terminal_next (s : Bool) :
    ∃ Y N : Input × ℕ → Prop, REPred Y ∧ REPred N ∧
      ∀ {e A F m G} (b x y : Bool) (r : ℕ), Coefficients machine e A →
        (x = true ↔ Inv A false) → (b = true → (y = true ↔ Inv A true)) →
        Step A F s (algebraicNames.val r) m G → (s = true → algebraicNames.val r = 0) →
        (Y ((b,x,y,e),r) ↔ Terminal (child A s (algebraicNames.val r) m) (old b s (algebraicNames.val r))) ∧
        (N ((b,x,y,e),r) ↔ ¬ Terminal (child A s (algebraicNames.val r) m) (old b s (algebraicNames.val r))) := by
  obtain ⟨Y,N,hy,hn,h⟩ := child_terminal s
  refine ⟨_,_,Euler.pre hy (request_pr s),Euler.pre hn (request_pr s),?_⟩
  intro e A F m G b x y r he hx hy hs hr
  let p := request s ((b,x,y,e),r)
  have hp : Coefficients machine p.2.2.1 A := by cases s <;> exact he
  have ho : Decision.Old s p A := by
    cases s
    · exact hy
    · exact fun _ => hx
  have hh : p.2.2.2 = r := by cases s <;> rfl
  have hc : decide (Eigen.Corner p) = old b s (algebraicNames.val r) := by
    apply Bool.eq_iff_iff.mpr
    cases s
    · simp [p,request,Eigen.Corner,old]
    · simp [p,request,Eigen.Corner,old,hr rfl]
  have hstep : Step A F s (algebraicNames.val p.2.2.2) m G := by rwa [hh]
  have hv := h hp ho hstep
  rw [hc,hh] at hv
  exact hv


/-- At the first step no parent branch labels are supplied. -/
theorem terminal_first (s : Bool) :
    ∃ Y N : ℕ × ℕ → Prop, REPred Y ∧ REPred N ∧
      ∀ {e A F m G r}, Coefficients machine e A →
        Step A F s (algebraicNames.val r) m G →
        (Y (e,r) ↔ Terminal (child A s (algebraicNames.val r) m) false) ∧
        (N (e,r) ↔ ¬ Terminal (child A s (algebraicNames.val r) m) false) := by
  obtain ⟨Y,N,hy,hn,h⟩ := child_terminal s
  have ht : Primrec (fun p : ℕ × ℕ => (false,false,p)) :=
    (Primrec.const false).pair ((Primrec.const false).pair .id)
  refine ⟨_,_,Euler.pre hy ht,Euler.pre hn ht,?_⟩
  intro e A F m G r he hs
  simpa [Eigen.Corner] using h (p := (false,false,e,r)) he (by simp [Decision.Old]) hs

end Plane.Foliate
