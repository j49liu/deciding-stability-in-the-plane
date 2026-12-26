import Plane.ChainWitness
import Plane.ChainIdealREWitness
import Plane.ChainIdealEq
import Plane.Search

/-! # Deciding equality to zero for finite Noetherian germs -/
noncomputable section
namespace Plane.Chain
open Euler Euler.Net Filter Topology Search Focal.Exact

def Refutes (e : ℕ) (p : Poly) :=
  ∃ s n : ℕ, value (initial e) (steps e s p n) ≠ 0

theorem refutes_re : REPred (fun a : ℕ × Poly => Refutes a.1 a.2) := by
  unfold Refutes
  apply enum_exists
  apply enum_exists
  have hu := Primrec.fst (α := (ℕ × Poly) × ℕ) (β := ℕ)
  have hv := Primrec.fst.comp hu
  have he := Primrec.fst.comp hv
  exact (value_known he (steps_pr he (Primrec.snd.comp hu) (Primrec.snd.comp hv) .snd)).ne_re
    (Known.zero _)

theorem refutes_iff {e : ℕ} {v : ℕ → Pt → ℝ} (h : System e v) (p : Poly) :
    Refutes e p ↔ ¬ Vanishes v p := by
  rw [vanishes_steps h]
  push Not
  rfl

theorem identity {D : ℕ → Prop} {e : ℕ → ℕ} {p : ℕ → Poly}
    {v : ℕ → ℕ → Pt → ℝ} (he : Primrec e) (hp : Primrec p)
    (h : ∀ i, D i → System (e i) (v i)) :
    DecidesOn D (fun i => Vanishes (v i) (p i)) :=
  race (Euler.pre (witness_re equal_re) (he.pair hp)) (Euler.pre refutes_re (he.pair hp))
    fun i hi => ⟨witness_iff (h i hi),refutes_iff (h i hi) _⟩

theorem zero_germ {D : ℕ → Prop} {F : ℕ → Pt → Pt}
    (h : ∀ e, D e → Represents e (F e)) :
    DecidesOn D (fun e => F e =ᶠ[𝓝 0] 0) := by
  have yes (k : Fin 2) := Euler.pre (witness_re equal_re) (Primrec.id.pair (field_pr .id k))
  have no (k : Fin 2) := Euler.pre refutes_re (Primrec.id.pair (field_pr .id k))
  apply race (both (yes 0) (yes 1)) (either (no 0) (no 1))
  intro e he
  obtain ⟨v,hv,hh⟩ := h e he
  have hz : F e =ᶠ[𝓝 0] 0 ↔ Vanishes v (field e 0) ∧ Vanishes v (field e 1) := by
    constructor
    · intro ha
      exact ⟨(ha.and hh).mono fun z hd => (hd.2 0).symm.trans (congrFun hd.1 0),
        (ha.and hh).mono fun z hd => (hd.2 1).symm.trans (congrFun hd.1 1)⟩
    rintro ⟨h₀,h₁⟩
    unfold Vanishes at h₀ h₁
    filter_upwards [hh,h₀,h₁] with z hf hz₀ hz₁
    funext k
    rw [hf]
    fin_cases k
    · exact hz₀
    · exact hz₁
  change ((Witness e (field e 0) ∧ Witness e (field e 1)) ↔ _) ∧
    ((Refutes e (field e 0) ∨ Refutes e (field e 1)) ↔ _)
  simp only [hz,witness_iff hv,refutes_iff hv,not_and_or,and_self]

end Plane.Chain
