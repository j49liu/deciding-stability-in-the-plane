import Plane.FoliateDecisionArc

/-! # The signed sector test and the first step at a nonisolated point -/

noncomputable section
namespace Plane.Foliate
open Euler Euler.Net AlgebraicSeries BlowupJet Filter Topology
open Resolve (Jet Expansion)

private theorem joint_re {D : ℕ → Eigen.Input → Prop} {W : ℕ → State → Prop}
    (hD : REPred (fun p : ℕ × Eigen.Input => D p.1 p.2))
    (hW : REPred (fun p : ℕ × State => W p.1 p.2)) :
    REPred (fun p : State => ∃ n, D n p.1 ∧ W n p) := by
  apply enum_exists
  have hd := Euler.pre hD ((Primrec.snd (α := State) (β := ℕ)).pair (Primrec.fst.comp .fst))
  have hw := Euler.pre hW ((Primrec.snd (α := State) (β := ℕ)).pair .fst)
  exact both hd hw

/-- A depth certificate and a signed search can start at any chart with
an isolated zero or nonvanishing center. -/
theorem signed_re (z : Bool) :
    ∃ Y : State → Prop, REPred Y ∧
      ∀ {e A F}, Coefficients machine e A → Expansion A F → Alone F →
        ∀ b x y r i j : Bool, (x = true ↔ Inv A false) →
          (b = true → (y = true ↔ Inv A true)) →
          (Y ((b,x,y,e),r,i,j) ↔ answer z (Incoming F (sign r) (region b i j))) := by
  obtain ⟨yes,no,hy,hn,hd⟩ := terminal_decision machine_re
  obtain ⟨Z,hz,he⟩ := Endpoint.pack z
  have hY : Correct yes Terminal := fun h b x y hx hv => (hd h b x y hx hv).1
  have hN : Correct no (fun A b => ¬Terminal A b) := fun h b x y hx hv => (hd h b x y hx hv).2
  let D := fun n => (extend yes)^[n] yes
  let W := fun n => (extendWalk z yes no Z)^[n] Z
  have hD : REPred (fun p : ℕ × Eigen.Input => D p.1 p.2) :=
    iterate_re hy (T := extend yes) (fun h => either (Euler.pre hy .snd) (children_re h))
  have hW : REPred (fun p : ℕ × State => W p.1 p.2) := by
    apply iterate_re hz (T := extendWalk z yes no Z)
    intro Y h
    exact either (both (Euler.pre hy (Primrec.fst.comp .snd)) (Euler.pre hz .snd))
      (both (Euler.pre hn (Primrec.fst.comp .snd)) (walk_re z h))
  refine ⟨fun p => ∃ n, D n p.1 ∧ W n p,?_,?_⟩
  · exact joint_re (D := D) (W := W) hD hW
  intro e A F hc hf ha b x y r i j hx hv
  have ht (n : ℕ) : D n (b,x,y,e) ↔ Level n A F b :=
    (iterate_correct hY n hc b x y hx hv).trans (Depth.iff_level hf ha)
  have hw (n : ℕ) (h : Level n A F b) := he.valid hY hN n hc hf ha b x y r i j hx hv h
  obtain ⟨n,hl⟩ := (reduction hf ha b).level
  exact ⟨fun ⟨l,hu,hw'⟩ => (hw l ((ht l).mp hu)).mp hw',
    fun h => ⟨n,(ht n).mpr hl,(hw n hl).mpr h⟩⟩

variable {F : Pt → Pt} {A : Jet} {e : ℕ}

theorem steps_nonzero (hf : Expansion A F) (hn : A ≠ 0) (s : Bool) (c : ℝ) :
    ∃ m G, Step A F s c m G := by
  obtain ⟨m,G,hl,_,hg,ht⟩ := maximal_lift s c hf hn
  exact ⟨m,G,hl,hg,ht.mono fun _ hh => hh.1⟩

open Axis Grid Set

/-- Between cuts the child is regular, even if its parent has a curve of zeros. -/
theorem Grid.Same.incoming_general {L : Labels} {x y : ℝ} {m : ℕ} {inv : Bool}
    {n : ℝ → ℕ} {G : ℝ → Pt → Pt}
    (hs : Same L x y) (h : Cover false e m inv L) (he : Coefficients machine e A)
    (hg : ∀ c, Step A F false c (n c) (G c))
    {r : ℝ} (hr : r ≠ 0) (u j : Bool) {corner : ℝ → Bool}
    (hb : ∀ c, c ≠ 0 → corner c = false) :
    Incoming (G x) (r * orientation false u (n x)) (region (corner x) u j) ↔
    Incoming (G y) (r * orientation false u (n y)) (region (corner y) u j) := by
  by_cases hxy : x = y
  · rw [hxy]
  have hl (c : ℝ) : n c = m := (hg c).leading.unique ((h.spec he).1 c)
  have hr' : r * orientation false u m ≠ 0 :=
    mul_ne_zero hr (mul_ne_zero (sign_ne _) (pow_ne_zero _ (sign_ne _)))
  have hv (c : ℝ) (hc : c ∉ cuts L) :
      Incoming (G c) (r * orientation false u (n c)) (region (corner c) u j) ↔
      sign u * (r * orientation false u m * numerator false c A (m,0) 0) < 0 := by
    obtain ⟨ht,hz⟩ := regular h he hc
    have hy := (hg c).expansion
    rw [hl] at hy
    have ha : Alone (G c) := by
      have h0 : G c 0 ≠ 0 := hy.center.trans_ne hz
      filter_upwards [hy.analytic.continuousAt.eventually_ne h0] with z hne hz'
      exact (hne hz').elim
    rw [hb c (fun e => hc (by rw [e];exact mem_insert ..)),hl,
      incoming_terminal hy ha hr' ht,Test,ite_eq_right hz]
    simp [child,divide]
  rw [hv x (hs.outside hxy),hv y (hs.symm.outside (Ne.symm hxy))]
  exact hs.normal h he hr' u

variable {m : Bool → ℝ → ℕ} {G : Bool → ℝ → Pt → Pt}

theorem region_constant_general (he : Coefficients machine e A)
    (hs : ∀ s c, Step A F s c (m s c) (G s c)) (b r i j : Bool) :
    VariesOnlyAt e (fun s c u =>
      compatible b i j s c u ∧ Incoming (G s c) (sign r * orientation s u (m s c))
        (region (old b s c) u (retained i j s u))) := by
  intro L d inv h x y hh u
  exact and_congr (hh.allowed ..)
    (hh.incoming_general h he (hs false) (sign_ne r) u _ (by intro c hc; simp [old,hc]))

theorem root_constant_general (he : Coefficients machine e A)
    (hs : ∀ s c, Step A F s c (m s c) (G s c)) :
    VariesOnlyAt e (fun s c u =>
      Incoming (G s c) (orientation s u (m s c)) (region false u false)) := by
  intro L d inv h x y hh u
  simpa only [one_mul] using hh.incoming_general h he (hs false) one_ne_zero u false
    (corner := fun _ => false) (fun _ _ => rfl)

end Plane.Foliate
