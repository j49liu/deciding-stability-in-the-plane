import Plane.TaylorSearchProgram

/-!
# Correctness of both signed searches on arbitrary nonzero Taylor germs

A split certifies one common bound for all its descendants. The
incidence flag of each new chart agrees for the two transformations,
although the powers divided out may differ.
-/
noncomputable section
namespace Plane.Foliate.TaylorSearch
open Euler.Net AlgebraicSeries Filter Topology
open Resolve (Jet Expansion GermMap incident)
open BlowupJet (machine sign)
open Focal.Exact (algebraicNames)
open TaylorLevel (Split split_iff)
open Route (Linked)

def Correct (z : Bool) (L : ℕ × State → Prop) :=
  ∀ {h B H A F b}, Coefficients machine h B → Expansion B H → Expansion A F →
    Linked (some b) H F → (∃ n, A (0,n) ≠ 0) → ∀ {e}, Coefficients machine e A →
      ∀ x y r i j : Bool, (x = true ↔ Inv A false) → (b = true → (y = true ↔ Inv A true)) →
        (L (h,(b,x,y,e),r,i,j) ↔ Resolve.Stop B H b ∧
          answer z (Incoming F (sign r) (region b i j)))

variable {A B : Jet} {H F G : GermMap} {a : Option Bool} {b s z : Bool}
    {L : ℕ × State → Prop} {n e h k m : ℕ}

theorem down (hh : Coefficients machine h B) (hb : Expansion B H)
    (hw : Linked a H F) (hd : Split n (h,a)) (hc : s = true → algebraicNames.val k = 0)
    (hs : Step A F s (algebraicNames.val k) m G) :
    ∃ B' H', Coefficients machine (BlowupJet.next h (false,s,k)) B' ∧ Expansion B' H' ∧
      Linked (some (incident a s (algebraicNames.val k))) H' G ∧
      Resolve.Level n B' H' (incident a s (algebraicNames.val k)) := by
  obtain ⟨_,t,ho,ht⟩ := (split_iff hh hb n a).mp hd
  obtain ⟨H',he,htrue,hl⟩ := ht s _ hc
  exact ⟨_,H',Resolve.program_step hh ho s k,he,hw.step hc htrue hs,hl⟩

theorem split_or_stop (hh : Coefficients machine h B) (hb : Expansion B H) :
    Resolve.Level (n+1) B H b ↔ Resolve.Stop B H b ∨ Split n (h,some b) := by
  rw [Resolve.Level,split_iff hh hb]
  rfl

theorem run_correct (hc : Correct z L) (hh : Coefficients machine h B) (hb : Expansion B H)
    (hf : Expansion A F) (hw : Linked (some b) H F) (ha : ∃ n, A (0,n) ≠ 0)
    (hl : Resolve.Level n B H b) :
    Signed z (fun p => run z L n ((n,h),p)) A F b := by
  induction n generalizing h b B H A F with
  | zero =>
    intro e he x y r i j hx hy
    exact (hc hh hb hf hw ha he x y r i j hx hy).trans (and_iff_right hl)
  | succ n ih =>
    have hn : A ≠ 0 := by
      obtain ⟨l,hl⟩ := ha
      exact fun h => hl (congrFun h (0,l))
    have hr (hd : Split n (h,some b)) :
        Signed z (fun p => walkExtra z (run z L n) advance ((n+1,h),p)) A F b := by
      choose m G ht using steps_nonzero hf hn
      apply walkExtra_iff hf hn ht
      intro s k hk
      obtain ⟨B',H',he',hb',hw',hl'⟩ := down hh hb hw hd hk (ht s _)
      exact ih he' hb' (ht s _).expansion hw' (ht s _).leading.divide hl'
    intro e he x y r i j hx hy
    change run z L (n+1) ((n+1,h),(b,x,y,e),r,i,j) ↔ _
    rw [run,Function.iterate_succ_apply',extend]
    change L (h,(b,x,y,e),r,i,j) ∨ Split n (h,some b) ∧
      walkExtra z (run z L n) advance ((n+1,h),(b,x,y,e),r,i,j) ↔ _
    rw [hc hh hb hf hw ha he x y r i j hx hy]
    constructor
    · rintro (⟨_,h⟩|⟨hd,h⟩)
      · exact h
      exact (hr hd he x y r i j hx hy).mp h
    intro h'
    exact ((split_or_stop hh hb).mp hl).imp (fun ht => ⟨ht,h'⟩)
      (fun hd => ⟨hd,(hr hd he x y r i j hx hy).mpr h'⟩)

theorem root_iff (hc : Correct z L) (he : Coefficients machine e A) (hf : Expansion A F)
    (hz : F 0 = 0) (hn : A ≠ 0) :
    (∃ n, root z L n e) ↔ answer z (Characteristic (complexify F)) := by
  have hu (n : ℕ) (hd : Split n (e,none)) :
      startExtra z (run z L n) advance ((n+1,e),e) ↔
        answer z (Characteristic (complexify F)) := by
    choose m G hs using steps_nonzero hf hn
    apply startExtra_iff he hf hn hz hs
    intro s k hk
    obtain ⟨B,H,hh,hb,hw,hl⟩ := down he hf (.start _) hd hk (hs s _)
    exact run_correct hc hh hb (hs s _).expansion hw (hs s _).leading.divide hl
  constructor
  · rintro ⟨n,hd,hs⟩
    exact (hu n hd).mp hs
  intro h'
  obtain ⟨m,n,ho,hs⟩ := Resolve.resolve hf hn
  have hd : Split n (e,none) := (split_iff he hf n none).mpr ⟨hz,m,ho,hs⟩
  exact ⟨n,hd,(hu n hd).mpr h'⟩

theorem search (z : Bool) :
    ∃ P : ℕ → Prop, Jump.Semi P ∧ ∀ {e A F}, Coefficients machine e A → Expansion A F →
      F 0 = 0 → A ≠ 0 → (P e ↔ answer z (Characteristic (complexify F))) := by
  obtain ⟨L,hl,hc⟩ := TaylorTip.endpoint z
  exact ⟨_,root_semi z hl,fun he hf hz hn => root_iff hc he hf hz hn⟩

end Plane.Foliate.TaylorSearch
