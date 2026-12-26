import Plane.ArmTree
import Plane.ArmSearchRE
import Plane.MarkDecision
import Plane.SlitSelect

/-!
# Computing the depth of the whole zero resolution

The distinguished answer zero means that the germ vanishes identically.
An answer n+1 certifies that the first blow-up and at most n further
blow-ups suffice in all real directions.
-/
noncomputable section
namespace Plane.Resolve.Arm
open Euler Euler.Net AlgebraicSeries Filter Topology
open Chain (Represents Witness field field_pr)

variable {F : GermMap} {A : Jet} {e n : ℕ}

theorem depth_iff (h : Represents e F) (hf : Expansion A F)
    (he : Coefficients Chain.graph e A) :
    depth e n ↔ Enough n A F none := by
  have hp : Data (start e) A F :=
    ⟨(BlowupJet.recode Chain.graph_re).mpr he,hf,F,h,.start _⟩
  exact ⟨hp.sound,hp.complete⟩

def Certifies (e j : ℕ) :=
  (j = 0 ∧ Witness e (field e 0) ∧ Witness e (field e 1)) ∨
  (0 < j ∧ depth e j)

theorem certifies_re : Scalar.Enumerable Certifies := by
  have yes (k : Fin 2) := Euler.pre (Chain.witness_re Chain.equal_re)
    (Primrec.id.pair (field_pr .id k))
  exact either (both (Primrec.eq.comp .snd (.const 0)).computablePred.to_re
    (Euler.pre (both (yes 0) (yes 1)) .fst))
    (both (Primrec.nat_lt.comp (.const 0) .snd).computablePred.to_re depth_re)

theorem exists_certificate (h : Represents e F) (hz : F 0 = 0) : ∃ j, Certifies e j := by
  obtain ⟨A,he,hf⟩ := h.coefficients
  by_cases ha : A = 0
  · subst A
    exact ⟨0,.inl ⟨rfl,(Chain.represents_zero h).mpr (Chain.zero_expansion.mp hf)⟩⟩
  obtain ⟨m,n,ho,hs⟩ := resolve hf ha
  exact ⟨n+1,.inr ⟨by omega,(depth_iff h hf he).mpr (.inr ⟨hz,m,ho,hs⟩)⟩⟩

def Resolution (F : GermMap) (j : ℕ) :=
  (j = 0 ∧ F =ᶠ[𝓝 0] 0) ∨ ∃ (m n : ℕ) (A : Jet), j = n+1 ∧ Expansion A F ∧
    Order A m ∧ ∀ s c, (s = true → c = 0) → ∃ G : GermMap,
      Expansion (child A m s c) G ∧
      (∀ᶠ z in 𝓝 (0:Pt), F (BlowupJet.chart s c z) = z 0 ^ m • G z) ∧
      Level n (child A m s c) G false

theorem Certifies.sound (hc : Certifies e n) (h : Represents e F) (hz : F 0 = 0) :
    Resolution F n := by
  rcases hc with ⟨rfl,hh⟩|⟨hn,hc⟩
  · exact .inl ⟨rfl,(Chain.represents_zero h).mp hh⟩
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨A,he,hf⟩ := h.coefficients
    have hl := (depth_iff h hf he).mp hc
    rw [Enough,Done] at hl
    rcases hl with (hh|⟨hh,_⟩)|⟨_,m,ho,hs⟩
    · exact (hh hz).elim
    · contradiction
    exact .inr ⟨m,n,A,rfl,hf,ho,hs⟩

private theorem choose_nat {P : ℕ → ℕ → Prop} (hp : Scalar.Enumerable P) :
    ∃ Y : ℕ → Part ℕ, Partrec Y ∧ ∀ e, (∃ j, P e j) → ∃ j ∈ Y e, P e j := by
  classical
  obtain ⟨w,T,hw,ht,hd,hs⟩ := Slit.test_search (P := fun q : ℕ × ℕ => P q.1 q.2)
    (D := fun e => ∃ j, P e j) hp (fun _ h => h)
  let b (e : ℕ) : ℕ →. Bool := fun n => Part.some (decide (T e n))
  have hr : Partrec (fun e => Nat.rfind (b e)) := Partrec.rfind ht.computablePred.decide.partrec
  refine ⟨_,hr.map (hw.to_comp.comp Computable.snd).to₂,?_⟩
  intro e he
  have hdom : (Nat.rfind (b e)).Dom := by rw [Nat.rfind_dom]; simpa [b] using hd e he
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp hdom
  exact ⟨w n,Part.mem_map w hn,hs e n (by simpa [b] using Nat.rfind_spec hn)⟩

theorem effective :
    ∃ Y : ℕ → Part ℕ, Partrec Y ∧ ∀ {e F}, Represents e F → F 0 = 0 →
      ∃ j ∈ Y e, Resolution F j := by
  obtain ⟨Y,hY,hs⟩ := choose_nat certifies_re
  refine ⟨Y,hY,?_⟩
  intro e F h hz
  obtain ⟨n,hn,hc⟩ := hs e (exists_certificate h hz)
  exact ⟨n,hn,hc.sound h hz⟩

end Plane.Resolve.Arm
