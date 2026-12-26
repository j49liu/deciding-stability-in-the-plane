import Plane.FocalAlgebraicPoly

/-! # Primitive recursive computations on sparse polynomials -/
noncomputable section
namespace Plane.Focal.Alg
open _root_.Scalar.Numeric

variable {α β : Type} [Primcodable α] [Primcodable β]

def RatName (f : α → ℝ) := ∃ g : α → QCode, Primrec g ∧ ∀ i, val (g i) = f i

namespace RatName
variable {f g : α → ℝ} {n : α → ℕ}

theorem lit {u : α → QCode} (hu : Primrec u) : RatName (fun i => val (u i)) :=
  ⟨u,hu,fun _ => rfl⟩

theorem nat (hn : Primrec n) : RatName (fun i => (n i:ℝ)) :=
  ⟨_,natQ_pr.comp hn,fun _ => nat_val _⟩

theorem zero : RatName (fun _ : α => 0) :=
  ⟨_,.const (natQ 0),fun _ => by simp⟩

theorem comp (hf : RatName f) {u : β → α} (hu : Primrec u) :
    RatName (fun j => f (u j)) := by
  obtain ⟨v,hv,hv'⟩ := hf
  exact ⟨_,hv.comp hu,fun _ => hv' _⟩

theorem mul (hf : RatName f) (hg : RatName g) : RatName (fun i => f i * g i) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact ⟨_,mulQ_pr.comp hu hv,fun i => by rw [mul_val,hu',hv']⟩

theorem add (hf : RatName f) (hg : RatName g) : RatName (fun i => f i + g i) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact ⟨_,addQ_pr.comp hu hv,fun i => by rw [add_val,hu',hv']⟩

theorem sub (hf : RatName f) (hg : RatName g) : RatName (fun i => f i - g i) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact ⟨_,subQ_pr.comp hu hv,fun i => by rw [sub_val,hu',hv']⟩

theorem pow (hf : RatName f) (hn : Primrec n) : RatName (fun i => f i ^ n i) := by
  obtain ⟨u,hu,hu'⟩ := hf
  have hp := Primrec.nat_rec (α := α) (g := fun i p => mulQ p.2 (u i))
    (.const (natQ 1)) (mulQ_pr.comp (Primrec.snd.comp .snd) (hu.comp .fst))
  refine ⟨_,hp.comp .id hn,fun i => ?_⟩
  dsimp only [id]
  generalize n i = m
  induction m with
  | zero => simp
  | succ m ih => simp only [pow_succ,mul_val,ih,hu']

theorem ite {p : α → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (hf : RatName f) (hg : RatName g) : RatName (fun i => if p i then f i else g i) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact ⟨_,Primrec.ite hp hu hv,fun i => by by_cases hi : p i <;> simp [hi,hu',hv']⟩

theorem lt (hf : RatName f) (hg : RatName g) : PrimrecPred (fun i => f i < g i) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact (ltQ_pr.comp hu hv).of_eq fun i => by simp [ltQ_iff,hu',hv']

theorem eq (hf : RatName f) (hg : RatName g) : PrimrecPred (fun i => f i = g i) := by
  apply ((hf.lt hg).not.and (hg.lt hf).not).of_eq
  intro i
  simp only [not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

theorem list {l : α → List β} (hl : Primrec l) {g : α → β → ℝ}
    (hg : RatName (fun x : α × β => g x.1 x.2)) :
    RatName (fun i => ((l i).map (g i)).sum) := by
  obtain ⟨u,hu,hu'⟩ := hg
  refine ⟨_,Primrec.list_foldr (h := fun i p => addQ (u (i,p.1)) p.2) hl
    (.const (natQ 0)) (addQ_pr.comp (hu.comp (Primrec.fst.pair (Primrec.fst.comp .snd)))
      (Primrec.snd.comp .snd)),fun i => ?_⟩
  dsimp only
  induction l i with
  | nil => simp
  | cons t s ih => simp only [List.foldr_cons,List.map_cons,List.sum_cons,add_val,hu',ih]

variable {p : α → Poly}
theorem eval (hp : Primrec p) (hf : RatName f) : RatName (fun i => atR (p i) (f i)) := by
  have hs := list hp (g := fun i t => val t.2 * f i^t.1)
    ((lit (Primrec.snd.comp .snd)).mul ((hf.comp .fst).pow (Primrec.fst.comp .snd)))
  convert hs using 1
  funext i
  induction p i with
  | nil => simp
  | cons t s ih => simp [ih]

theorem low' (hp : Primrec p) (hf : RatName f) (hg : RatName g) :
    RatName (fun i => low (p i) (f i) (g i)) := by
  refine list hp (g := fun i t => if val t.2 < 0 then val t.2 * g i^t.1
      else val t.2 * f i^t.1) ?_
  have hv : RatName (fun t : α × (ℕ × QCode) => val t.2.2) := lit (Primrec.snd.comp .snd)
  exact ite (hv.lt zero) (hv.mul ((hg.comp .fst).pow (Primrec.fst.comp .snd)))
    (hv.mul ((hf.comp .fst).pow (Primrec.fst.comp .snd)))

end RatName

theorem weight_pr : Primrec weight := by
  apply (Primrec.list_foldr (h := fun _ p => p.1.1+p.2) (Primrec.id (α := Poly))
    (.const 0) (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd))).of_eq
  intro p
  induction p with
  | nil => rfl
  | cons t s ih => simp [weight] at ih ⊢; exact ih

theorem der_pr : Primrec der := by
  exact Primrec.list_map (g := fun _ (t : ℕ × QCode) => (t.1-1,mulQ t.2 (natQ t.1)))
    (Primrec.id (α := Poly)) ((Primrec.nat_sub.comp (Primrec.fst.comp .snd) (.const 1)).pair
      (mulQ_pr.comp (Primrec.snd.comp .snd) (natQ_pr.comp (Primrec.fst.comp .snd))))

end Plane.Focal.Alg
