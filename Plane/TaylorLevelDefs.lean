import Plane.ArmTree
import Plane.TaylorTipMarker

/-!
# Bounded resolution of the zero set on Taylor input

Each node keeps the divided Taylor program and the incidence of
exceptional axes. The stopping test reads the marked-graph certificate
directly from this program.
-/
noncomputable section
namespace Plane.Foliate.TaylorLevel
open Euler.Net AlgebraicSeries BlowupJet Filter Topology
open Resolve (Jet GermMap Clear Candidates Order Expansion incident)
open Resolve.Arm (Done Enough enough_some)
open Focal.Exact (algebraicNames)

abbrev Node := ℕ × Option Bool

def leaf (p : Node) :=
  Clear p.1 ∨ p.2 = some false ∧ ∃ m,
    TaylorTip.Marker p.1 0 m ∨ TaylorTip.Marker p.1 1 m

def descend (p : Node) (s : Bool) (r : ℕ) (b : Bool) : Node :=
  (BlowupJet.next p.1 (false,s,r),Resolve.Route.change (s,b,r) p.2)

def visit (Y : Node → Prop) (p : Node) (s : Bool) (r : ℕ) :=
  ∃ b : Bool, Resolve.Route.Good (s,b,r) ∧ Y (descend p s r b)

def sides (Y : Node → Prop) (p : Node) (m t : ℕ) :=
  visit Y p true origin ∧ ∃ w : Candidates, Resolve.Cover m t false w ∧
    ∀ i < w.length, visit Y p false (w.getD i (0,0)).1

def branch (Y : Node → Prop) (p : Node) :=
  query machine Zero p.1 0 0 ∧ ∃ m, OrderAt p.1 (false,false,0) m ∧
    ∃ t, Isolates.Valid machine p.1 m t ∧ sides Y p m t

def extendTree (Y : Node → Prop) (p : Node) := leaf p ∨ branch Y p
def search (n : ℕ) := extendTree^[n] leaf
def Split (n : ℕ) (p : Node) := branch (search n) p

variable {A : Jet} {F : GermMap} {e n : ℕ}

theorem leaf_iff (he : Coefficients machine e A) (hf : Expansion A F) (a : Option Bool) :
    leaf (e,a) ↔ Done A F a := by
  simp only [leaf,Clear,Done,query_nonzero he,hf.center,TaylorTip.marker_iff he hf]
  apply or_congr_right
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨m,⟨_,h⟩ | ⟨_,h⟩⟩ <;> exact ⟨m,h⟩
  rintro ⟨m,ψ,hψ⟩
  refine ⟨m,?_⟩
  by_cases h₀ : A (0,m) 0 = 0
  · have h₁ : A (0,m) 1 ≠ 0 := by
      intro h₁
      exact hψ.regular (funext fun i => by fin_cases i <;> assumption)
    exact .inr ⟨h₁,ψ,hψ⟩
  exact .inl ⟨h₀,ψ,hψ⟩

def Correct (n : ℕ) (Y : Node → Prop) :=
  ∀ {e : ℕ} {A : Jet} {F : GermMap}, Coefficients machine e A → Expansion A F →
    ∀ a : Option Bool, Y (e,a) ↔ Enough n A F a

theorem branch_iff {Y : Node → Prop} (hy : Correct n Y)
    (he : Coefficients machine e A) (hf : Expansion A F) (a : Option Bool) :
    branch Y (e,a) ↔ F 0 = 0 ∧ ∃ m, Order A m ∧
      ∀ s c, (s = true → c = 0) → ∃ G : GermMap,
        Expansion (Resolve.child A m s c) G ∧
        (∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) ∧
        Resolve.Level n (Resolve.child A m s c) G (incident a s c) := by
  constructor
  · rintro ⟨hz,m,ho,t,ht,hv,L,hL,hs⟩
    have ho := (Resolve.program_order he).mp ho
    refine ⟨hf.center.trans ((query_zero he _ _).mp hz),m,ho,?_⟩
    intro s c hr
    obtain ⟨G,hg,hf'⟩ := hf.step ho s c
    refine ⟨G,hg,hf',?_⟩
    by_cases hx : Resolve.child A m s c (0,0) = 0
    · obtain ⟨r,rfl,hu⟩ : ∃ r, c = algebraicNames.val r ∧ visit Y (e,a) s r := by
        cases s
        · obtain ⟨r,hm,he'⟩ := hL.mem he ht hx
          obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
          have hh := hs i hi
          rw [List.getD_eq_getElem _ _ hi] at hh
          exact ⟨_,he',hh⟩
        exact ⟨_,(hr rfl).trans origin_eq.symm,hv⟩
      obtain ⟨b,hb,hv⟩ := hu
      have hl := (hy (Resolve.program_step he ho s r) hg (Resolve.Route.change (s,b,r) a)).mp hv
      rw [hb.inc,enough_some] at hl
      exact hl
    exact Resolve.Stop.level (.inl (by rw [hg.center]; exact hx)) _
  rintro ⟨hz,m,ho,hs⟩
  obtain ⟨t,ht⟩ := table_exists he m
  have hv (s : Bool) (r : ℕ) (hc : s = true → algebraicNames.val r = 0) :
      visit Y (e,a) s r := by
    obtain ⟨G,hg,_,hn⟩ := hs s _ hc
    obtain ⟨b,hb⟩ := Resolve.Arm.good hc
    refine ⟨b,hb,(hy (Resolve.program_step he ho s r) hg (Resolve.Route.change (s,b,r) a)).mpr ?_⟩
    rw [hb.inc,enough_some]
    exact hn
  obtain ⟨L,hL⟩ := Resolve.cover_exists he ht ho false
  exact ⟨(query_zero he 0 0).mpr (hf.center.symm.trans hz),m,
    (Resolve.program_order he).mpr ho,t,ht,hv true _ (fun _ => origin_eq),
    L,hL,fun i _ => hv false _ (by simp)⟩

theorem search_correct (n : ℕ) : Correct n (search n) := by
  induction n with
  | zero => exact fun h f a => leaf_iff h f a
  | succ n ih =>
    intro e A F he hf a
    rw [search,Function.iterate_succ_apply',extendTree,Enough]
    exact or_congr (leaf_iff he hf a) (branch_iff ih he hf a)

theorem split_iff (he : Coefficients machine e A) (hf : Expansion A F)
    (n : ℕ) (a : Option Bool) :
    Split n (e,a) ↔ F 0 = 0 ∧ ∃ m, Order A m ∧
      ∀ s c, (s = true → c = 0) → ∃ G : GermMap,
        Expansion (Resolve.child A m s c) G ∧
        (∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) ∧
        Resolve.Level n (Resolve.child A m s c) G (incident a s c) :=
  branch_iff (search_correct n) he hf a

end Plane.Foliate.TaylorLevel
