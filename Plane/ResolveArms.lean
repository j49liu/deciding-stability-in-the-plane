import Plane.ResolvePersist
import Plane.ResolveGraph

/-! # Resolution of the zero set of any nonzero real analytic pair -/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries BlowupJet Filter Topology

variable {A : Jet} {F : GermMap} {b : Bool} {a t m n : ℕ} {ψ : ℝ → ℝ}

theorem no_bad (h : Bad A F b a t) : False := by
  classical
  have hw : ∃ n, ∃ A F b a t, Bad A F b a t ∧ cost b a t = n :=
    ⟨_,A,F,b,a,t,h,rfl⟩
  have hn : Minimal (Nat.find hw) := fun {A F b a t} h =>
    Nat.find_min' hw ⟨A,F,b,a,t,h,rfl⟩
  obtain ⟨B,G,s,i,j,hg,he⟩ := Nat.find_spec hw
  rw [← he] at hn
  obtain ⟨rfl,_⟩ := hg.next hn
  exact hg.impossible hn

theorem Mark.graph (h : Mark A F m ψ) (hf : Expansion A F) :
    ∀ᶠ z in 𝓝 (0:Pt), F z = 0 ↔ z 1 = ψ (z 0) := by
  have he : ∃ k, A (0,m) k ≠ 0 := by
    by_contra! he
    exact h.regular (funext he)
  obtain ⟨k,hk⟩ := he
  apply hf.zero_graph (k := k) h.pos h.analytic h.zero h.vanish
  rw [hf.axis_deriv]
  exact mul_ne_zero (by positivity) hk

def Stop (A : Jet) (F : GermMap) (b : Bool) :=
  F 0 ≠ 0 ∨ b = false ∧ ∃ m ψ, Mark A F m ψ

def Level : ℕ → Jet → GermMap → Bool → Prop
  | 0 => Stop
  | n+1 => fun A F b => Stop A F b ∨ F 0 = 0 ∧ ∃ m, Order A m ∧
    ∀ s c, (s = true → c = 0) → ∃ G : GermMap,
      Expansion (child A m s c) G ∧
      (∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) ∧
      Level n (child A m s c) G (corner b s c)

theorem Stop.level (h : Stop A F b) (n : ℕ) : Level n A F b := by
  cases n
  · exact h
  · exact Or.inl h

theorem Order.uniform (ho : Order A m) {G : Bool → ℝ → GermMap} {b : Bool → ℝ → Bool}
    (hg : ∀ s c, Expansion (child A m s c) (G s c))
    (h : ∀ s c, (s = true → c = 0) →
      ∀ᶠ n in atTop, Level n (child A m s c) (G s c) (b s c)) :
    ∀ᶠ n in atTop, ∀ s c, (s = true → c = 0) →
      Level n (child A m s c) (G s c) (b s c) := by
  apply eventually_all.mpr
  intro s
  have he : ∀ᶠ n in atTop, ∀ c ∈ {c : ℝ | child A m s c (0,0) = 0},
      (s = true → c = 0) → Level n (child A m s c) (G s c) (b s c) := by
    apply (eventually_all_finite (ho.finite s)).mpr
    intro c _
    by_cases hc : s = true → c = 0
    · exact (h s c hc).mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ hd => (hc hd).elim
  filter_upwards [he] with n hn c hc
  by_cases hz : child A m s c (0,0) = 0
  · exact hn c hz hc
  · exact Stop.level (.inl (by rw [(hg s c).center];exact hz)) n

theorem Finished.bound (h : Finished A F b) : ∀ᶠ n in atTop, Level n A F b := by
  induction h with
  | unit hu => exact Eventually.of_forall fun n => Stop.level (.inl hu) n
  | mark hm => exact Eventually.of_forall fun n => Stop.level (.inr ⟨rfl,_,_,hm⟩) n
  | @split A F b m hz ho G ht hg _ ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ho.uniform (b := corner b) hg ih)
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    cases n with
    | zero => omega
    | succ n =>
      exact Or.inr ⟨hz,m,ho,fun s c hc =>
        ⟨G s c,hg _ _,ht _ _,hN n (by omega) s c hc⟩⟩

/-- The first blow-up has no old exceptional component. A single depth
works for every real direction. No isolation assumption is imposed. -/
theorem resolve (hf : Expansion A F) (hne : A ≠ 0) :
    ∃ m n, Order A m ∧ ∀ s c, (s = true → c = 0) → ∃ G : GermMap,
      Expansion (child A m s c) G ∧
      (∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) ∧
      Level n (child A m s c) G false := by
  obtain ⟨m,ho⟩ := order_exists hne
  choose G hg ht using hf.step ho
  have hs (s : Bool) (c : ℝ) : Finished (child A m s c) (G s c) false := by
    by_contra hh
    exact no_bad (t := 0) ⟨hg s c,ho.newAxis s c,by simp,hh⟩
  obtain ⟨n,hn⟩ := (ho.uniform (b := fun _ _ => false) hg
    (fun s c _ => (hs s c).bound)).exists
  exact ⟨m,n,ho,fun s c hc => ⟨G s c,hg _ _,ht _ _,hn s c hc⟩⟩

end Plane.Resolve
