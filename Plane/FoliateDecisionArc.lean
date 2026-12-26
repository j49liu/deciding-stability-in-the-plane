import Plane.FoliateAnswer
import Plane.FoliateWalkRE
import Plane.Search

/-!
# Deciding the existence of a characteristic trajectory

Both answer searches have to certify a common upper bound on the
depth of every exceptional branch. The choice of that bound is local
to the certificate. It is never supplied with the input program.
-/
noncomputable section
namespace Plane.Foliate
open Euler Euler.Net AlgebraicSeries BlowupJet
open Resolve (Expansion Jet)

variable {g : Isolates.Graph} {D : ℕ → Prop} {V : ℕ → Pt → Pt}

theorem sign_search (hg : Isolates.Enumerable g) (z : Bool) :
    ∃ P : ℕ → Prop, REPred P ∧ ∀ {e A F}, Coefficients g e A →
      Expansion A F → Alone F → F 0 = 0 →
      (P e ↔ answer z (Characteristic (complexify F))) := by
  obtain ⟨R,hr,ht⟩ := effective hg
  obtain ⟨yes,no,hy,hn,hd⟩ := terminal_decision machine_re
  obtain ⟨Z,hz,he⟩ := Endpoint.pack z
  have hY : Correct yes Terminal := fun h b x y hx hv => (hd h b x y hx hv).1
  have hN : Correct no (fun A b => ¬Terminal A b) := fun h b x y hx hv => (hd h b x y hx hv).2
  let W := fun n => start z ((extendWalk z yes no Z)^[n] Z)
  have hw : Scalar.Enumerable W := walk_program z hy hn hz
  refine ⟨fun e => ∃ n, R e n ∧ W n (BlowupJet.compile hg e),?_,?_⟩
  · apply enum_exists
    exact both hr (Resolve.use_re .snd ((compile_pr hg).comp .fst) hw)
  intro e A F hc hf ha h0
  obtain ⟨hb,n,hrn⟩ := ht hc hf ha
  have hs (j : ℕ) (hj : R e j) : W j (BlowupJet.compile hg e) ↔
      answer z (Characteristic (complexify F)) := by
    obtain ⟨m,G,hg',hl⟩ := (hb j).mp hj
    exact Valid.start_iff (he.valid hY hN j) ((recode hg).mpr hc) hf ha h0 hg' hl
  exact ⟨fun ⟨j,hj,h⟩ => (hs j hj).mp h,fun h => ⟨n,hrn,(hs n hrn).mpr h⟩⟩

theorem decision (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Coefficients g e A ∧ Expansion A (V e) ∧
      Alone (V e) ∧ V e 0 = 0) :
    Search.DecidesOn D (fun e => Characteristic (complexify (V e))) := by
  obtain ⟨Y,hy,hh⟩ := sign_search hg true
  obtain ⟨N,hn,h'⟩ := sign_search hg false
  apply Search.race hy hn
  intro e he
  obtain ⟨A,hc,hf,ha,hz⟩ := h e he
  exact ⟨hh hc hf ha hz,h' hc hf ha hz⟩

end Plane.Foliate
