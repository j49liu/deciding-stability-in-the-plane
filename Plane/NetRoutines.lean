import Plane.NetGrid

/-!
# Euler steps from a partial oracle for field values

A successful oracle call returns a rational pair approximating the field
to precision 1/d. The next mesh point is then exact rational arithmetic.
We require totality and uniform accuracy only at the field index in use.
-/

noncomputable section
namespace Plane.Euler.Net
open Scalar Machine Numeric

def shift (d : ℕ) (x y : QCode) := addQ x (mulQ (invQ (natQ d)) y)

def update (d i j : ℕ) := Encodable.encode
  (shift d (unpack i).1 (unpack j).1,shift d (unpack i).2 (unpack j).2)

theorem update_pr : Primrec (fun z : ℕ × ℕ × ℕ => update z.1 z.2.1 z.2.2) := by
  have hd : Primrec (fun z : ℕ × ℕ × ℕ => invQ (natQ z.1)) :=
    invQ_pr.comp (natQ_pr.comp .fst)
  have hi : Primrec (fun z : ℕ × ℕ × ℕ => unpack z.2.1) :=
    unpack_pr.comp (Primrec.fst.comp .snd)
  have hj : Primrec (fun z : ℕ × ℕ × ℕ => unpack z.2.2) :=
    unpack_pr.comp (Primrec.snd.comp .snd)
  exact Primrec.encode.comp ((addQ_pr.comp (Primrec.fst.comp hi)
    (mulQ_pr.comp hd (Primrec.fst.comp hj))).pair
    (addQ_pr.comp (Primrec.snd.comp hi) (mulQ_pr.comp hd (Primrec.snd.comp hj))))

theorem update_pt (d i j : ℕ) : pt (update d i j) = pt i + ((1:ℝ)/d) • pt j := by
  funext k
  fin_cases k <;> simp only [Fin.zero_eta,Fin.mk_one,pt_zero,pt_one,update,unpack_encode,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,shift,add_val,mul_val,inv_val,nat_val,one_div]

structure Oracle where
  bound : ℕ → ℕ → ℕ → Prop
  value : ℕ → ℕ → ℕ → ℕ → Prop
  bound_re : REPred (fun z : ℕ × ℕ × ℕ => bound z.1 z.2.1 z.2.2)
  value_re : REPred (fun z : ℕ × ℕ × ℕ × ℕ => value z.1 z.2.1 z.2.2.1 z.2.2.2)

structure Accurate (o : Oracle) (e : ℕ) (F : Pt → Pt) : Prop where
  get : ∀ R, ∃ M, o.bound e R M
  bounds : ∀ R M, o.bound e R M → Bounds F R M
  next : ∀ d, 0 < d → ∀ i, ∃ j, o.value e d i j
  approx : ∀ d, 0 < d → ∀ i j, o.value e d i j → ‖pt j - F (pt i)‖ ≤ (1:ℝ)/d

def step (o : Oracle) (e d i j : ℕ) := ∃ k, o.value e d i k ∧ update d i k = j

private theorem restrict {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : PrimrecPred q) : REPred (fun x => p x ∧ q x) := by
  obtain ⟨b,hb,he⟩ := bounded_matrix hp
  let T (x : α) (n : ℕ) := BoundedTrace (b x) n ∧ q x
  have ht : PrimrecRel T := PrimrecPred.and
    (boundedTrace_primrecRel.comp (hb.comp .fst) .snd) (hq.comp .fst)
  apply (exists_re (P := T) (PrimrecPred.computablePred ht)).of_eq
  intro x
  simp only [T,he x,predicate_iff_exists_bound,exists_and_right]

private theorem pre {α β : Type} [Primcodable α] [Primcodable β]
    {P : β → Prop} {f : α → β} (hp : REPred P) (hf : Primrec f) :
    REPred (fun x => P (f x)) := Partrec.comp hp hf.to_comp

theorem step_re (o : Oracle) :
    REPred (fun z : ℕ × ℕ × ℕ × ℕ => step o z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold step
  apply Index.project_enumerable (P := fun (z : ℕ × ℕ × ℕ × ℕ) k =>
    o.value z.1 z.2.1 z.2.2.1 k ∧ update z.2.1 z.2.2.1 k = z.2.2.2)
  have hd : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  have hi : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have hj : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have h : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ => (z.1.1,z.1.2.1,z.1.2.2.1,z.2)) :=
    (Primrec.fst.comp .fst).pair (hd.pair (hi.pair .snd))
  have h₁ := pre (P := fun z : ℕ × ℕ × ℕ × ℕ => o.value z.1 z.2.1 z.2.2.1 z.2.2.2)
    o.value_re h
  have h₂ := Primrec.eq.comp (update_pr.comp (hd.pair (hi.pair .snd))) hj
  exact restrict h₁ h₂

def routines (o : Oracle) : Routines := ⟨o.bound,step o,o.bound_re,step_re o⟩

theorem valid {o : Oracle} {e : ℕ} {F : Pt → Pt} (h : Accurate o e F) :
    Valid grid (routines o) e F := by
  refine ⟨h.get,h.bounds,?_,?_⟩
  · intro d hd i
    obtain ⟨k,hk⟩ := h.next d hd i
    exact ⟨_,k,hk,rfl⟩
  · rintro d hd i j ⟨k,hk,rfl⟩
    change ‖pt (update d i k) - (pt i + ((1:ℝ)/d) • F (pt i))‖ ≤ _
    rw [update_pt,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg
      (by positivity),sq]
    exact mul_le_mul_of_nonneg_left (h.approx _ hd _ _ hk) (by positivity)

end Plane.Euler.Net
