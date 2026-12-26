import Plane.FoliateGrid

/-!
# Enumerating full grids and testing all or some of their points

The list of cuts contains the origin and the first projection of every
label. Neither the cuts nor the sample points have to be distinct.
-/
noncomputable section
namespace Plane.Foliate.Grid
open Euler BlowupJet
open Focal.Exact (algebraicNames Known)

variable {α : Type} [Primcodable α] {w : α → List ℕ} {P : α → ℕ → Prop}

private theorem item_re (hw : Primrec w) (hp : REPred (fun x : α × ℕ => P x.1 x.2)) :
    REPred (fun x : α × ℕ => P x.1 ((w x.1).getD x.2 0)) :=
  Euler.pre hp (Primrec.fst.pair ((Primrec.list_getD 0).comp (hw.comp .fst) .snd))

theorem all_re (hw : Primrec w) (hp : REPred (fun x : α × ℕ => P x.1 x.2)) :
    REPred (fun i => ∀ r ∈ w i, P i r) := by
  apply (enum_all (P := fun i n => P i ((w i).getD n 0))
    (Primrec.list_length.comp hw) (item_re hw hp)).of_eq
  intro i
  constructor
  · intro h r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hr
    simpa only [List.getD_eq_getElem _ _ hn] using h n hn
  intro h n hn
  rw [List.getD_eq_getElem _ _ hn]
  exact h _ (List.getElem_mem hn)

theorem some_re (hw : Primrec w) (hp : REPred (fun x : α × ℕ => P x.1 x.2)) :
    REPred (fun i => ∃ r ∈ w i, P i r) := by
  have hn := Primrec.nat_lt.comp (Primrec.snd (α := α) (β := ℕ))
    (Primrec.list_length.comp (hw.comp .fst))
  apply (enum_exists (P := fun i n => n < (w i).length ∧ P i ((w i).getD n 0))
    (both hn.computablePred.to_re (item_re hw hp))).of_eq
  intro i
  constructor
  · rintro ⟨n,h,hp⟩
    exact ⟨_,List.getElem_mem h,by simpa only [List.getD_eq_getElem _ _ h] using hp⟩
  rintro ⟨r,hr,hp⟩
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨n,hn,by rwa [List.getD_eq_getElem _ _ hn]⟩

def cutList (L : Axis.Labels) : List ℕ := origin :: L.map Prod.fst

theorem cutList_pr : Primrec cutList :=
  Primrec.list_cons.comp (.const origin)
    (Primrec.list_map (g := fun _ : Axis.Labels => Prod.fst) .id (Primrec.fst.comp .snd))

theorem cutList_eq (L : Axis.Labels) :
    cuts L = algebraicNames.val '' {r | r ∈ cutList L} := by
  ext a
  simp [cuts,cutList,Set.mem_image]
  aesop

private theorem cuts_re {L : α → Axis.Labels} {Q : α → ℝ → Prop}
    (hl : Primrec L) (hq : REPred (fun x : α × ℕ => Q x.1 (algebraicNames.val x.2))) :
    REPred (fun i => ∀ a ∈ cuts (L i), Q i a) := by
  apply (all_re (P := fun i r => Q i (algebraicNames.val r)) (cutList_pr.comp hl) hq).of_eq
  intro i
  rw [cutList_eq]
  simp

private theorem points_re {f : α → ℝ} (hw : Primrec w) (hf : Known algebraicNames f) :
    REPred (fun i => f i ∈ points (w i)) :=
  some_re (P := fun i r => algebraicNames.val r = f i) hw
    ((Known.code algebraicNames .snd).eq_re (hf.comp .fst))

private theorem midpoint_re {f g : α → ℝ} (hw : Primrec w)
    (hf : Known algebraicNames f) (hg : Known algebraicNames g) :
    REPred (fun i => (f i + g i) / 2 ∈ points (w i)) := by
  have hc := Known.code algebraicNames (Primrec.snd (α := α) (β := ℕ))
  apply (some_re (P := fun i r => algebraicNames.val r + algebraicNames.val r = f i + g i)
    hw ((hc.add hc).eq_re ((hf.add hg).comp .fst))).of_eq
  intro i
  apply exists_congr
  intro r
  apply and_congr Iff.rfl
  constructor <;> intro h <;> linarith

theorem full_re : REPred (fun p : Axis.Labels × List ℕ => Full p.1 p.2) := by
  apply cuts_re (L := Prod.fst) .fst
  have ha := Known.code algebraicNames (Primrec.snd (α := Axis.Labels × List ℕ) (β := ℕ))
  have hw := Primrec.snd.comp (Primrec.fst (α := Axis.Labels × List ℕ) (β := ℕ))
  apply both (points_re hw ha)
  apply both (points_re hw (ha.sub (Known.one _)))
  apply both (points_re hw (ha.add (Known.one _)))
  apply cuts_re (L := fun x : (Axis.Labels × List ℕ) × ℕ => x.1.1) (Primrec.fst.comp .fst)
  exact midpoint_re (hw.comp .fst) (ha.comp .fst) (Known.code algebraicNames .snd)

end Plane.Foliate.Grid
