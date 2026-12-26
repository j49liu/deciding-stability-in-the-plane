import Plane.ProbeEither
import Plane.NetRoutines
import Scalar.AnalyticBall

/-! # Local certificates and a compact universal quantifier

A check at (i,d) must hold throughout the closed ball of radius 1/d
about the rational point i. Completeness is local in the center and
eventual in the precision. Checks can be partial outside the promise.
-/
noncomputable section
namespace Plane.Probe
open Euler Euler.Net Scalar Numeric Set Metric Filter Topology

abbrev Input (α : Type) := α × ℕ × ℕ

def Close (x : Pt) (A : ℕ → ℕ → Prop) :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ i d, N ≤ d → dist (pt i) x < ε → A i d

variable {x : Pt} {A B : ℕ → ℕ → Prop}

theorem Close.mono (ha : Close x A) (h : ∀ i d, A i d → B i d) : Close x B := by
  obtain ⟨ε,he,N,hN⟩ := ha
  exact ⟨ε,he,N,fun i d hd hx => h _ _ (hN i d hd hx)⟩

theorem Close.and (ha : Close x A) (hb : Close x B) : Close x (fun i d => A i d ∧ B i d) := by
  obtain ⟨ε,he,N,hN⟩ := ha
  obtain ⟨δ,hd,M,hM⟩ := hb
  exact ⟨min ε δ,lt_min he hd,max N M,fun i d h hx =>
    ⟨hN i d (max_le_iff.mp h).1 (lt_min_iff.mp hx).1,
      hM i d (max_le_iff.mp h).2 (lt_min_iff.mp hx).2⟩⟩

theorem Close.pure (ha : ∀ i d, A i d) : Close x A :=
  ⟨1,one_pos,0,fun i d _ _ => ha i d⟩

theorem Close.fine {ε : ℝ} (he : 0 < ε) :
    Close x (fun i d => dist (pt i) x < ε ∧ 1/(d:ℝ) < ε) := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  refine ⟨ε,he,k+1,fun i d h hi => ⟨hi,?_⟩⟩
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast h)) hk

def Boxed (x : Pt) (i d : ℕ) := ‖x - pt i‖ ≤ 1/(d:ℝ)

variable {α β : Type} [Primcodable α] [Primcodable β]
abbrev Region (α : Type) := α → Pt → Prop

def Tested (D P : Region α) : Prop :=
  ∃ T : Input α → Prop, REPred T ∧
    (∀ a x, D a x → ∀ i d, Boxed x i d → T (a,i,d) → P a x) ∧
    ∀ a x, D a x → P a x → Close x (fun i d => T (a,i,d))

variable {D P Q : Region α}

theorem Tested.and (hp : Tested D P) (hq : Tested D Q) :
    Tested D (fun a x => P a x ∧ Q a x) := by
  obtain ⟨T,ht,hs,h⟩ := hp
  obtain ⟨U,hu,hr,h'⟩ := hq
  exact ⟨_,both ht hu,fun a x hx i d hi hv => ⟨hs a x hx i d hi hv.1,hr a x hx i d hi hv.2⟩,
    fun a x hx hv => (h a x hx hv.1).and (h' a x hx hv.2)⟩

theorem Tested.or (hp : Tested D P) (hq : Tested D Q) :
    Tested D (fun a x => P a x ∨ Q a x) := by
  obtain ⟨T,ht,hs,h⟩ := hp
  obtain ⟨U,hu,hr,h'⟩ := hq
  refine ⟨_,either ht hu,fun a x hx i d hi hv => hv.imp (hs a x hx i d hi) (hr a x hx i d hi),?_⟩
  rintro a x hx (hv|hv)
  · exact (h a x hx hv).mono fun _ _ => Or.inl
  exact (h' a x hx hv).mono fun _ _ => Or.inr

theorem Tested.guard (hp : Tested D P) (hq : Tested (fun a x => D a x ∧ P a x) Q) :
    Tested D (fun a x => P a x ∧ Q a x) := by
  obtain ⟨T,ht,hs,h⟩ := hp
  obtain ⟨U,hu,hr,h'⟩ := hq
  refine ⟨_,both ht hu,fun a x hx i d hi hv => ?_,
    fun a x hx hv => (h a x hx hv.1).and (h' a x ⟨hx,hv.1⟩ hv.2)⟩
  have h₁ := hs a x hx i d hi hv.1
  exact ⟨h₁,hr a x ⟨hx,h₁⟩ i d hi hv.2⟩

theorem Tested.iff (hp : Tested D P) (he : ∀ a x, D a x → (P a x ↔ Q a x)) : Tested D Q := by
  obtain ⟨T,ht,hs,h⟩ := hp
  exact ⟨T,ht,fun a x hx i d hi hv => (he a x hx).mp (hs a x hx i d hi hv),
    fun a x hx hv => h a x hx ((he a x hx).mpr hv)⟩

end Plane.Probe
