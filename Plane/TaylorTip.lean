import Plane.TaylorTipOrder

/-!
# Signed search at an endpoint of a Taylor chart

At a regular center the local solver applies directly. At a marked
center the common graph factor is removed first. The old vertical flag
persists, and the quotient's horizontal flag is read from its Taylor
coefficients.
-/
noncomputable section
namespace Plane.Foliate.TaylorTip
open Euler Euler.Net Filter Topology AlgebraicSeries
open Resolve (Expansion Jet GermMap Clear clear_re)
open BlowupJet (machine sign query_nonzero)
open Jump (Semi)
open Route (testSides LocalSearch)

def quotient (e h : ℕ) (l : Fin 2) (m k : ℕ) :=
  ShearJet.drop (TaylorShear.recode e h l m) k

def sides (z : Bool) (Y : State → Prop) (x r i : Bool) (k g : ℕ) :=
  ∃ v, Flag g true v ∧ testSides z Y x v r i k g

def branch (z : Bool) (Y : State → Prop) (p : ℕ × State) (l : Fin 2) (m k : ℕ) :=
  let e := p.2.1.2.2.2
  Marker p.1 l m ∧ Precisely e p.1 l m k ∧
    sides z Y p.2.1.2.1 p.2.2.1 p.2.2.2.1 k (quotient e p.1 l m k)

def leaf (z : Bool) (Y : State → Prop) (p : ℕ × State) :=
  (Clear p.1 ∧ Y p.2) ∨ p.2.1.1 = false ∧
    ∃ a : ℕ × ℕ, ∃ l : Fin 2, branch z Y p l a.1 a.2

variable {Y : State → Prop}

section
variable {α : Type} [Primcodable α] {x r i : α → Bool} {k g m : α → ℕ} {p : α → ℕ × State}

theorem sides_semi (z : Bool) (hy : REPred Y) (hx : Primrec x) (hr : Primrec r)
    (hi : Primrec i) (hk : Primrec k) (hg : Primrec g) :
    Semi (fun t => sides z Y (x t) (r t) (i t) (k t) (g t)) := by
  have ht (v : Bool) := (flag_semi hg true v).both
    (Semi.of_re (Route.testSides_re z hy hx v hr hi hk hg))
  apply ((ht false).either (ht true)).of_eq
  intro t
  simp [sides]

theorem branch_semi (z : Bool) (hy : REPred Y) (hp : Primrec p)
    (l : Fin 2) (hm : Primrec m) (hk : Primrec k) :
    Semi (fun t => branch z Y (p t) l (m t) (k t)) := by
  have hh := Primrec.fst.comp hp
  have hq := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hp))
  have he := Primrec.snd.comp (Primrec.snd.comp hq)
  have hs := Primrec.snd.comp (Primrec.snd.comp hp)
  have hg := ShearJet.drop_pr.comp (TaylorShear.recode_pr he hh (.const l) hm) hk
  apply (marker_semi.pre (hh.pair ((Primrec.const l).pair hm))).both
  apply (precisely_semi he hh (.const l) hm hk).both
  exact sides_semi z hy (Primrec.fst.comp hq) (Primrec.fst.comp hs)
    (Primrec.fst.comp (Primrec.snd.comp hs)) hk hg

theorem leaf_semi (z : Bool) (hy : REPred Y) : Semi (leaf z Y) := by
  apply (Semi.of_re (both (Euler.pre clear_re .fst) (Euler.pre hy .snd))).either
  apply (Semi.of_re (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp .snd))
    (.const false)).computablePred.to_re).both
  apply Semi.exists
  have hp := Primrec.fst (α := ℕ × State) (β := ℕ × ℕ)
  have ht (l : Fin 2) := branch_semi z hy hp l (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  apply ((ht 0).either (ht 1)).of_eq
  intro t
  constructor
  · exact fun h => h.elim (fun h₀ => ⟨0,h₀⟩) (fun h₁ => ⟨1,h₁⟩)
  rintro ⟨l,hl⟩
  fin_cases l
  · exact .inl hl
  exact .inr hl
end


private theorem sides_iff {z x : Bool} {e h m k : ℕ} {A B : Jet} {F H : GermMap}
    {l : Fin 2} {ψ : ℝ → ℝ} (hy : LocalSearch z Y)
    (hh : Coefficients machine h B) (hb : Expansion B H)
    (hf : Expansion A F) (hw : Route.Linked (some false) H F)
    (he : Coefficients machine e A) (hx : x = true ↔ Inv A false)
    (hl : B (0,m) l ≠ 0) (hψ : Resolve.Mark B H m ψ) (hk : Route.Exact F ψ k)
    (r i j : Bool) :
    sides z Y x r i k (quotient e h l m k) ↔
      answer z (Incoming F (sign r) (region false i j)) := by
  have hs : TaylorShear.Solves H l m ψ := hψ.vanish l _ (by have := hψ.pos; omega)
  have hg : Route.Graph F ψ := hw.mark hb hψ
  obtain ⟨G,C,hG,ha,ht⟩ := hg.divide hf hψ.analytic hψ.zero hk
  obtain ⟨U,hU⟩ := BlowupLift.Taylor.of_analytic (sheared_analytic hf.analytic hψ.analytic hψ.zero)
  have hc := TaylorShear.coefficients he hf hh hb hψ.pos hl hψ.analytic hψ.zero hs hU
  have hd : Coefficients machine (quotient e h l m k) C := ShearJet.drop_coeff hc hU hG ht
  have hx' := hx.trans (Route.flag_exceptional hψ.zero hf hG ht).symm
  have hv {v : Bool} (hy' : v = true ↔ Inv C true) :=
    Route.testSides_iff hy hf hG hd ha hψ.analytic hψ.zero hk.1 ht hx' hy' r i j
  constructor
  · rintro ⟨v,hu,hv'⟩
    exact (hv ((flag_iff hd true v).mp hu)).mp hv'
  classical
  intro hu
  exact ⟨decide (Inv C true),(flag_iff hd true _).mpr decide_eq_true_iff,
    (hv decide_eq_true_iff).mpr hu⟩

theorem endpoint (z : Bool) :
    ∃ L : ℕ × State → Prop, Semi L ∧
      ∀ {h B H A F b}, Coefficients machine h B → Expansion B H → Expansion A F →
        Route.Linked (some b) H F → (∃ n, A (0,n) ≠ 0) → ∀ {e}, Coefficients machine e A →
          ∀ x y r i j : Bool, (x = true ↔ Inv A false) → (b = true → (y = true ↔ Inv A true)) →
            (L (h,(b,x,y,e),r,i,j) ↔ Resolve.Stop B H b ∧
              answer z (Incoming F (sign r) (region b i j))) := by
  obtain ⟨W,hr,hy⟩ := Signed.search z
  refine ⟨leaf z W,leaf_semi z hr,?_⟩
  intro h B H A F b hh hb hf hw hn e he x y r i j hx ht
  have hu : Clear h ↔ H 0 ≠ 0 := (query_nonzero hh 0 0).trans (by rw [hb.center])
  constructor
  · rintro (⟨hc,h₁⟩|⟨hb',⟨m,k⟩,l,hm,hk,h₁⟩)
    · have hc' := hu.mp hc
      exact ⟨.inl hc',(hy hf (hw.clear hb hc') b he x y r i j hx ht).mp h₁⟩
    change b = false at hb'
    subst b
    obtain ⟨hl,ψ,hψ⟩ := (marker_iff hh hb l m).mp hm
    have hk' := (precisely_iff he hf hh hb hl hψ k).mp hk
    exact ⟨.inr ⟨rfl,m,ψ,hψ⟩,(sides_iff hy hh hb hf hw he hx hl hψ hk' r i j).mp h₁⟩
  rintro ⟨hs,h₁⟩
  rcases hs with hc|⟨rfl,m,ψ,hψ⟩
  · exact .inl ⟨hu.mpr hc,(hy hf (hw.clear hb hc) b he x y r i j hx ht).mpr h₁⟩
  have hreg : ∃ l, B (0,m) l ≠ 0 := by
    by_contra! hzero
    exact hψ.regular (funext hzero)
  obtain ⟨l,hl⟩ := hreg
  have hg : Route.Graph F ψ := hw.mark hb hψ
  obtain ⟨k,hk⟩ := hg.exact hf hψ.analytic hψ.zero hn
  exact .inr ⟨rfl,(m,k),l,(marker_iff hh hb l m).mpr ⟨hl,ψ,hψ⟩,
    (precisely_iff he hf hh hb hl hψ k).mpr hk,
    (sides_iff hy hh hb hf hw he hx hl hψ hk r i j).mpr h₁⟩

end Plane.Foliate.TaylorTip
