import Plane.ShearWalkSigned

/-! # Carrying an auxiliary program through a signed blow-up step -/

noncomputable section
namespace Plane.Foliate
open Euler Euler.Net AlgebraicSeries BlowupJet
open Resolve (Jet Expansion)
open Focal.Exact (algebraicNames)

variable {D : Type}

def walkExtra (z : Bool) (Y : D × State → Prop) (move : D → Bool → ℕ → D) (p : D × State) :=
  gather z p.2.1.2.2.2 fun s k u =>
    if z then allowed p.2 s k u ∧ visit (fun q => Y (move p.1 s k,q)) p.2 s k u
    else ¬ allowed p.2 s k u ∨ visit (fun q => Y (move p.1 s k,q)) p.2 s k u

def startExtra (z : Bool) (Y : D × State → Prop) (move : D → Bool → ℕ → D) (p : D × ℕ) :=
  gather z p.2 fun s k u => visitRoot (fun q => Y (move p.1 s k,q)) p.2 s k u

variable {z b : Bool} {move : D → Bool → ℕ → D} {d : D}

section
variable {A : Jet} {F : Pt → Pt} {Y : D × State → Prop} {e : ℕ}
    {m : Bool → ℝ → ℕ} {G : Bool → ℝ → Pt → Pt}

theorem walkExtra_iff (hf : Expansion A F) (hn : A ≠ 0)
    (hs : ∀ s c, Step A F s c (m s c) (G s c))
    (h : ∀ s k, (s = true → algebraicNames.val k = 0) →
      Signed z (fun p => Y (move d s k,p))
        (child A s (algebraicNames.val k) (m s (algebraicNames.val k)))
        (G s (algebraicNames.val k)) (old b s (algebraicNames.val k))) :
    Signed z (fun p => walkExtra z Y move (d,p)) A F b := by
  intro e he x y r i j hx hy
  change walkExtra z Y move (d, ((b,x,y,e),r,i,j)) ↔ _
  rw [region_step hf hs,walkExtra]
  refine gather_iff he hn ?_ (region_constant_general he hs b r i j)
  intro s k u hc
  have hv := Signed.visit_iff (z := z) (Y := fun p => Y (move d s k,p)) (h s k hc) he hx hy (hs s _) hc r i j u
  rw [hv]
  cases z <;> simp only [answer,allowed,Bool.false_eq_true,ite_false,ite_true,not_and_or]

theorem startExtra_iff (he : Coefficients machine e A) (hf : Expansion A F) (hn : A ≠ 0)
    (hz : F 0 = 0) (hs : ∀ s c, Step A F s c (m s c) (G s c))
    (h : ∀ s k, (s = true → algebraicNames.val k = 0) →
      Signed z (fun p => Y (move d s k,p))
        (child A s (algebraicNames.val k) (m s (algebraicNames.val k)))
        (G s (algebraicNames.val k)) false) :
    startExtra z Y move (d,e) ↔ answer z (Characteristic (complexify F)) := by
  rw [root_step hf hz hs,startExtra]
  exact gather_iff he hn (fun s k u hc => Signed.root_iff (h s k hc) he (hs s _) u)
    (root_constant_general he hs)
end

section
variable [Primcodable D] {Y : ℕ → D × State → Prop}

private theorem packed_extra {α : Type} [Primcodable α]
    (hy : REPred (fun p : ℕ × D × State => Y p.1 p.2))
    (f : α → ℕ × D) (hf : Primrec f)
    (P : (State → Prop) → α → Prop)
    (hp : ∀ T : ℕ → State → Prop, REPred (fun p : ℕ × State => T p.1 p.2) →
      ∀ g : α → ℕ, Primrec g → REPred (fun x => P (T (g x)) x)) :
    REPred (fun x => P (fun q => Y (f x).1 ((f x).2,q)) x) := by
  cases isEmpty_or_nonempty α with
  | inl h =>
    apply ((Primrec.eq.comp (Primrec.id (α := α)) .id).computablePred.to_re).of_eq
    intro x
    exact isEmptyElim x
  | inr h =>
    obtain ⟨x⟩ := h
    let read (n : ℕ) := (Encodable.decode (α := ℕ × D) n).getD (f x)
    have hr : Primrec read := Primrec.option_getD.comp .decode (.const _)
    let T (n : ℕ) (p : State) := Y (read n).1 ((read n).2,p)
    have hd := hr.comp (Primrec.fst (α := ℕ) (β := State))
    have ht := Euler.pre hy ((Primrec.fst.comp hd).pair ((Primrec.snd.comp hd).pair .snd))
    apply (hp T ht _ (Primrec.encode.comp hf)).of_eq
    intro a
    simp only [T,read,Encodable.encodek,Option.getD_some]

set_option maxHeartbeats 700000 in
theorem walkExtra_re (z : Bool) (hm : ∀ s, Primrec₂ (fun d k => move d s k))
    (hy : REPred (fun p : ℕ × D × State => Y p.1 p.2)) :
    REPred (fun p : ℕ × D × State => walkExtra z (Y p.1) move p.2) := by
  unfold walkExtra
  apply gather_re z (Decision.index.comp (Primrec.fst.comp (Primrec.snd.comp .snd)))
  intro s u
  have h := Primrec.fst (α := ℕ × D × State) (β := ℕ)
  have hi := Primrec.snd.comp h
  have he := Primrec.fst.comp h
  have hd := Primrec.fst.comp hi
  have hs := Primrec.snd.comp hi
  have hg := hs.pair Primrec.snd
  have hb := Euler.pre (blocked_re s u) hg
  have ha := Euler.pre (allowed_re s u) hg
  have hv := packed_extra (Y := Y) hy _ (he.pair ((hm s).comp hd .snd))
    (fun T p => visit T p.1.2.2 s p.2 u) (by
      intro T ht g h'
      have hq := Euler.pre (visit_re (Y := T) ht s u) ((h'.pair hs).pair .snd)
      exact hq)
  cases z
  · exact either hb hv
  exact both ha hv

set_option maxHeartbeats 700000 in
theorem startExtra_re (z : Bool) (hm : ∀ s, Primrec₂ (fun d k => move d s k))
    (hy : REPred (fun p : ℕ × D × State => Y p.1 p.2)) :
    REPred (fun p : ℕ × D × ℕ => startExtra z (Y p.1) move p.2) := by
  unfold startExtra
  apply gather_re z (Primrec.snd.comp .snd)
  intro s u
  have h := Primrec.fst (α := ℕ × D × ℕ) (β := ℕ)
  have hi := Primrec.snd.comp h
  have he := Primrec.fst.comp h
  have hd := Primrec.fst.comp hi
  have hs := Primrec.snd.comp hi
  have hv := packed_extra (Y := Y) hy _ (he.pair ((hm s).comp hd .snd))
    (fun T p => visitRoot T p.1.2.2 s p.2 u) (by
      intro T ht g h'
      have hq := Euler.pre (rootVisit_re (Y := T) ht s u) ((h'.pair hs).pair .snd)
      exact hq)
  exact hv

end
end Plane.Foliate
