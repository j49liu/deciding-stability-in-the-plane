import Plane.AdaptEffective
import Plane.SlitSelect
import Plane.FoliateGridRE
import Plane.FoliateInterval

/-! # Computing finite tables on the exceptional line -/
noncomputable section
namespace Plane.Foliate.Adapt
open Euler Euler.Net AlgebraicSeries BlowupJet Axis
open Focal.Exact (algebraicNames)
open Resolve (Expansion Jet)

theorem select {α : Type} [Primcodable α] [Inhabited α]
    {P : ℕ → α → Prop} (hp : REPred (fun q : ℕ × α => P q.1 q.2)) :
    ∃ Y : ℕ → Part α, Partrec Y ∧ ∀ e, (∃ j, P e j) → ∃ j ∈ Y e, P e j := by
  classical
  obtain ⟨w,T,hw,ht,hd,hs⟩ := Slit.test_search (P := fun q : ℕ × α => P q.1 q.2)
    (D := fun e => ∃ j, P e j) hp (fun _ h => h)
  let b (e : ℕ) : ℕ →. Bool := fun n => Part.some (decide (T e n))
  have hr : Partrec (fun e => Nat.rfind (b e)) := Partrec.rfind ht.computablePred.decide.partrec
  refine ⟨_,hr.map (hw.to_comp.comp Computable.snd).to₂,?_⟩
  intro e he
  have hdom : (Nat.rfind (b e)).Dom := by rw [Nat.rfind_dom]; simpa [b] using hd e he
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp hdom
  exact ⟨w n,Part.mem_map w hn,hs e n (by simpa [b] using Nat.rfind_spec hn)⟩

abbrev Table := ℕ × Bool × Axis.Labels × List ℕ

def Table.Valid (e : ℕ) (s : Bool) (t : Table) :=
  Cover s e t.1 t.2.1 t.2.2.1 ∧ Grid.Full t.2.2.1 t.2.2.2

theorem table_re (s : Bool) : REPred (fun p : ℕ × Table => Table.Valid p.1 s p.2) := by
  have hu := Primrec.snd (α := ℕ) (β := Table)
  have hr := Primrec.snd.comp (Primrec.snd.comp hu)
  exact both (cover_re Primrec.fst (Primrec.fst.comp hu) (Primrec.fst.comp (Primrec.snd.comp hu))
    (Primrec.fst.comp hr) s) (Euler.pre Grid.full_re hr)

theorem tables (s : Bool) :
    ∃ Y : ℕ → Part Table, Partrec Y ∧
      ∀ {e A}, Coefficients machine e A → A ≠ 0 → ∃ t ∈ Y e, Table.Valid e s t := by
  obtain ⟨Y,hY,he⟩ := select (P := fun e t => Table.Valid e s t) (table_re s)
  refine ⟨Y,hY,?_⟩
  intro e A hf hn
  obtain ⟨m,x,L,hL⟩ := cover_exists hf hn s
  obtain ⟨w,hw⟩ := Grid.exists_full L
  exact he e ⟨(m,x,L,w),hL,hw⟩

theorem depth (g : Isolates.Graph) (hg : Isolates.Enumerable g) :
    ∃ Y : ℕ → Part ℕ, Partrec Y ∧
      ∀ {e A F}, Coefficients g e A → Expansion A F → Alone F →
        ∃ n ∈ Y e, ∃ (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt),
          (∀ s c, Step A F s c (m s c) (G s c)) ∧
          ∀ s c, (s = true → c = 0) → AdaptLevel n (child A s c (m s c)) (G s c) false := by
  obtain ⟨R,hR,h⟩ := adapted_effective hg
  obtain ⟨Y,hY,he⟩ := select (P := R) hR
  refine ⟨Y,hY,?_⟩
  intro e A F hf hu ha
  obtain ⟨hw,hn⟩ := h hf hu ha
  obtain ⟨n,hn,hq⟩ := he e hn
  exact ⟨n,hn,(hw n).mp hq⟩

end Plane.Foliate.Adapt
