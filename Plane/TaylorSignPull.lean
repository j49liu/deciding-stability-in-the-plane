import Plane.TaylorSignDefs

/-! # Pulling tests back without dividing by exceptional powers -/

noncomputable section
namespace Plane.Foliate.TaylorSign
open Euler.Net Filter Topology
open BlowupJet (chart machine_re transformed_re transformed_coeff)
open Isolates.Level (read)

theorem direct_pr {α : Type} [Primcodable α] {e k : α → ℕ}
    (he : Primrec e) (s : Bool) (hk : Primrec k) :
    Primrec (fun x => direct (e x) s (k x)) :=
  (BlowupJet.compile_pr (transformed_re machine_re)).comp
    (BlowupJet.code_pr he (.const false) (.const s) hk)

theorem shift_pr {α : Type} [Primcodable α] {q : α → Query} {k : α → ℕ}
    (hq : Primrec q) (s : Bool) (hk : Primrec k) :
    Primrec (fun x => shift (q x) s (k x)) := by
  apply Primrec.list_map (g := fun x (t : ℕ × Bool) => (direct t.1 s (k x),t.2)) hq
  exact ((direct_pr (Primrec.fst.comp .snd) s (hk.comp .fst)).pair (Primrec.snd.comp .snd)).to₂

theorem named_pull {e : ℕ} {f : Pt → ℝ} (h : TaylorAlg.Named e f) (s : Bool) (k : ℕ) :
    TaylorAlg.Named (direct e s k) (f ∘ chart s (read k)) := by
  obtain ⟨A,F,he,hf,ht⟩ := h
  refine ⟨BlowupJet.pull s (read k) A,F ∘ chart s (read k),?_,
    BlowupJet.pull_near s (read k) hf,(Resolve.chart_tendsto s (read k)).eventually ht⟩
  exact (BlowupJet.recode (transformed_re machine_re)).mpr (transformed_coeff he false s k)

theorem Represents.pull {q : Query} {P : Pt → Prop} (h : Represents q P) (s : Bool) (k : ℕ) :
    Represents (shift q s k) (P ∘ chart s (read k)) := by
  obtain ⟨fs,hf,he⟩ := h
  refine ⟨fs.map (fun t => (t.1 ∘ chart s (read k),t.2)),?_,?_⟩
  · clear he
    induction hf with
    | nil => exact .nil
    | cons ht _ ih => exact .cons ⟨named_pull ht.1 s k,ht.2⟩ ih
  filter_upwards [(Resolve.chart_tendsto s (read k)).eventually he] with z hz
  simpa only [Function.comp_apply,List.forall_mem_map] using hz

end Plane.Foliate.TaylorSign
