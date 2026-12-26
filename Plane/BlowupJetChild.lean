import Plane.BlowupJetFlags

/-!
# Deciding the adapted-point test in a centered chart

The input consists of two bits, a program for the parent and the name
of the algebraic center. The bits say whether the selected direction
is an old branch at slope zero and, if present, whether it is invariant.
Both bits can be false on the first blow-up.
-/
noncomputable section
namespace Plane.BlowupJet.Eigen
open AlgebraicSeries Euler Euler.Net Filter Topology
open Focal.Exact (algebraicNames Known)

abbrev ChildInput := Bool × Bool × ℕ × ℕ

def Corner (p : ChildInput) := p.1 = true ∧ algebraicNames.val p.2.2.2 = 0

def step (s : Bool) (p : ChildInput) : Step := (true,s,p.2.2.2)

def child (s : Bool) (p : ChildInput) := BlowupJet.next p.2.2.1 (step s p)

theorem child_pr (s : Bool) : Primrec (child s) := by
  have ht := Primrec.snd.comp (Primrec.snd (α := Bool) (β := Bool × ℕ × ℕ))
  exact next_pr.comp (Primrec.fst.comp ht)
    ((Primrec.const true).pair ((Primrec.const s).pair (Primrec.snd.comp ht)))

def check (s : Bool) (Y : Input → Prop) (p : ChildInput) :=
  ∃ b x : Bool, (b = true ↔ Corner p) ∧ New s p.2.2.1 x ∧ Y (b,x,p.2.1,child s p)

private theorem exists_bool {α : Type} [Primcodable α] {P : α → Bool → Prop}
    (h : ∀ b, REPred (fun p => P p b)) : REPred (fun p => ∃ b, P p b) := by
  apply (either (h false) (h true)).of_eq
  intro p
  simp

theorem check_re {Y} (s : Bool) (hy : REPred Y) : REPred (check s Y) := by
  have ht := Primrec.snd.comp (Primrec.snd (α := Bool) (β := Bool × ℕ × ℕ))
  have hc := Known.code algebraicNames (Primrec.snd.comp ht)
  have hb (b : Bool) : REPred (fun p : ChildInput => p.1 = b) :=
    (Primrec.eq.comp .fst (.const b)).computablePred.to_re
  have hk (b : Bool) : REPred (fun p => b = true ↔ Corner p) := by
    cases b
    · apply (either (hb false) (ne_re hc (Known.zero _))).of_eq
      rintro ⟨a,t⟩
      cases a <;> simp [Corner]
    · simpa [Corner] using both (hb true) (hc.eq_re (Known.zero _))
  unfold check
  apply exists_bool
  intro b
  apply exists_bool
  intro x
  exact both (hk b) (both (new_re (Primrec.fst.comp ht) (.const x) s)
    (Euler.pre hy ((Primrec.const b).pair ((Primrec.const x).pair
      ((Primrec.fst.comp .snd).pair (child_pr s))))))

def Updated (s : Bool) (p : ChildInput) (A : JetData) (F G : LocalMap) :=
  ∃ m, Leading m (stepRaw (step s p) A) ∧
    (∀ᶠ z in 𝓝 (0:Pt), HasSum (term (divide m (stepRaw (step s p) A)) z) (G z)) ∧
    ∀ᶠ z in 𝓝 (0:Pt), stepField (step s p) F z = z 0^m • G z

variable {s : Bool} {p : ChildInput} {A : JetData} {F G : LocalMap}

theorem updated_exists (h : Represents p.2.2.1 A F) (s : Bool) :
    ∃ G, Updated s p A F G := by
  obtain ⟨m,hm,_⟩ := h.exists_order (step s p)
  obtain ⟨G,hg,he⟩ := h.next hm
  exact ⟨G,m,(orderAt_iff h.1 _ _).mp hm,hg.2.2,he⟩

def Old (s : Bool) (p : ChildInput) (F : LocalMap) :=
  p.1 = true → (p.2.1 = true ↔ (if s then InvX F else InvY F))

open Classical in
theorem check_spec {Y : Input → Prop} {Q : Bool → LocalMap → Prop}
    (hy : ∀ {e A F}, Coefficients machine e A → HasFPowerSeriesAt F (series A) 0 →
      ∀ b x y : Bool, (x = true ↔ InvX F) → (b = true → (y = true ↔ InvY F)) →
        (Y (b,x,y,e) ↔ Q b F))
    (h : Represents p.2.2.1 A F) (ho : Old s p F) (hu : Updated s p A F G) :
    check s Y p ↔ Q (decide (Corner p)) G := by
  obtain ⟨m,hm,hs,he⟩ := hu
  have hf := (expansion hs).1
  have hc := next_coeff h.1 hm
  have hk : decide (Corner p) = true → (p.2.1 = true ↔ InvY G) := by
    intro hb
    obtain ⟨hb,hz⟩ := of_decide_eq_true hb
    have he' : ∀ᶠ z in 𝓝 (0:Pt), adj s 0 z (F (chart s 0 z)) = z 0^m • G z := by
      simpa [stepField,step,transform,hz] using he
    exact (ho hb).trans (inherited hf.continuousAt he').symm
  have ht (x : Bool) (hx : New s p.2.2.1 x) :
      Y (decide (Corner p),x,p.2.1,child s p) ↔ Q (decide (Corner p)) G :=
    hy hc hf _ _ _ (hx.correct (c := p.2.2.2) h hm hs) hk
  constructor
  · rintro ⟨b,x,hb,hx,hy⟩
    have he : b = decide (Corner p) := Bool.eq_iff_iff.mpr (hb.trans decide_eq_true_iff.symm)
    subst b
    exact (ht x hx).mp hy
  · intro hq
    obtain ⟨x,hx⟩ := new_exists h s
    exact ⟨_,x,decide_eq_true_iff,hx,(ht x hx).mpr hq⟩

open Classical in
theorem child_adapted (s : Bool) :
    ∃ Y N : ChildInput → Prop, REPred Y ∧ REPred N ∧
      ∀ {p A F}, Represents p.2.2.1 A F → Old s p F →
        (∃ G, Updated s p A F G) ∧
        ∀ G, Updated s p A F G →
          (Y p ↔ Adapted (decide (Corner p)) G) ∧
          (N p ↔ ¬ Adapted (decide (Corner p)) G) := by
  obtain ⟨Y,N,hy,hn,h⟩ := adapted machine_re
  refine ⟨check s Y,check s N,check_re s hy,check_re s hn,?_⟩
  intro p A F hp ho
  refine ⟨updated_exists hp s,fun G hu => ?_⟩
  exact ⟨check_spec (Q := Adapted) (fun he hf b x y hx hv => (h he hf b x y hx hv).1) hp ho hu,
    check_spec (Q := fun b F => ¬ Adapted b F)
      (fun he hf b x y hx hv => (h he hf b x y hx hv).2) hp ho hu⟩

end Plane.BlowupJet.Eigen
