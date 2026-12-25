import Plane.ReturnSigns
import Plane.ReturnFlow
import Scalar.Hierarchy

/-!
# An effective limit procedure for local stability

Each stage checks two bounded machine traces for one candidate radius.
The iteration keeps only the evidence at the smallest certified radius.
The state index is shifted by one so index zero means no observation yet.
-/
namespace Plane.Return
open Filter Set Topology Scalar Scalar.Machine

namespace Predictor

abbrev State := ℕ × Bool
abbrev Test := ℕ × ℕ → ℕ

def answer (v : State) : Bool × Bool := if v.1 = 0 then (true,false) else (v.2,v.2)

def update (I O : Test) (e s : ℕ) (v : State) : State :=
  let j := s.unpair.1
  let t := s.unpair.2
  if v.1 ≤ j then
    if BoundedTrace (I (e,j)) t then (j+1,true)
    else if BoundedTrace (O (e,j)) t then (j+1,false) else v
  else v

def state (I O : Test) (e : ℕ) : ℕ → State :=
  Nat.rec (0,false) (update I O e)

def predict (I O : Test) (e s : ℕ) := answer (state I O e s)

variable {I O : Test} {e : ℕ}

theorem state_pr (hi : Primrec I) (ho : Primrec O) : Primrec₂ (state I O) := by
  let g (x : ℕ) (p : ℕ × State) := update I O x p.1 p.2
  suffices h : Primrec₂ g from Primrec.nat_rec (.const (0,false)) h
  let A := ℕ × ℕ × State
  have j : Primrec (fun x : A => x.2.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp .snd))
  have t : Primrec (fun x : A => x.2.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp .snd))
  have v : Primrec (fun x : A => x.2.2) := Primrec.snd.comp .snd
  exact Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp v) j)
    (Primrec.ite (boundedTrace_primrecRel.comp (hi.comp (Primrec.fst.pair j)) t)
      ((Primrec.succ.comp j).pair (.const true))
      (Primrec.ite (boundedTrace_primrecRel.comp (ho.comp (Primrec.fst.pair j)) t)
        ((Primrec.succ.comp j).pair (.const false)) v)) v

theorem predict_pr (hi : Primrec I) (ho : Primrec O) : Primrec₂ (predict I O) := by
  have ha : Primrec answer := Primrec.ite (Primrec.eq.comp .fst (.const 0)) (.const _)
    (Primrec.snd.pair .snd)
  exact ha.comp (state_pr hi ho)

theorem step (I O : Test) (e s : ℕ) :
    state I O e (s+1) = update I O e s (state I O e s) := rfl

theorem mono (I O : Test) (e : ℕ) : Monotone (fun n => (state I O e n).1) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [step]
  unfold update
  dsimp only
  split_ifs <;> try omega

/-- An index is eventually covered whenever one comparison at it succeeds. -/
theorem covers {j : ℕ} (h : Predicate (I (e,j)) ∨ Predicate (O (e,j))) :
    ∀ᶠ s in atTop, j < (state I O e s).1 := by
  have ht : ∃ t, BoundedTrace (I (e,j)) t ∨ BoundedTrace (O (e,j)) t := by
    simp only [exists_or, ← predicate_iff_exists_bound]
    exact h
  obtain ⟨t,ht⟩ := ht
  suffices h : j < (state I O e (Nat.pair j t + 1)).1 by
    filter_upwards [eventually_ge_atTop (Nat.pair j t + 1)] with s hs using
      h.trans_le (mono I O e hs)
  rw [step]
  simp only [update,Nat.unpair_pair]
  split_ifs <;> first | omega | tauto

/-- The sampling assumptions concern two semidecisions. -/
structure Tests (I O : Test) (e : ℕ) (P : ℝ → ℝ) (x : ℕ → ℝ) (a : ℝ) : Prop where
  germ : Germ P a
  interval : ∀ j, x j ∈ Ioo 0 a
  smaller : StrictAnti x
  zero : Tendsto x atTop (𝓝 0)
  inward : ∀ j, Predicate (I (e,j)) ↔ P (x j) < x j
  outward : ∀ j, Predicate (O (e,j)) ↔ x j < P (x j)

variable {P : ℝ → ℝ} {x : ℕ → ℝ} {a : ℝ}

def Evidence (P : ℝ → ℝ) (x : ℕ → ℝ) (v : State) : Prop :=
  v.1 = 0 ∨ ∃ j, (v = (j+1,true) ∧ P (x j) < x j) ∨
                  (v = (j+1,false) ∧ x j < P (x j))

theorem Tests.sound (T : Tests I O e P x a) (s : ℕ) :
    Evidence P x (state I O e s) := by
  induction s with
  | zero => exact Or.inl rfl
  | succ s ih =>
    rw [step]
    simp only [update]
    split_ifs with hj hi ho
    · exact Or.inr ⟨_,Or.inl ⟨rfl,(T.inward _).mp (boundedTrace_sound hi)⟩⟩
    · exact Or.inr ⟨_,Or.inr ⟨rfl,(T.outward _).mp (boundedTrace_sound ho)⟩⟩
    · exact ih
    · exact ih

def Correct (L A : Prop) (v : Bool × Bool) : Prop :=
  (v.1 = true ↔ L) ∧ (v.2 = true ↔ A)

theorem Tests.center (T : Tests I O e P x a) (hc : ∀ r ∈ Ioo 0 a, P r = r)
    (s : ℕ) : predict I O e s = (true,false) := by
  rcases T.sound s with h | ⟨j,⟨_,hj⟩|⟨_,hj⟩⟩
  · simp [predict,answer,h]
  · exact (hj.ne (hc _ (T.interval _))).elim
  · exact (hj.ne' (hc _ (T.interval _))).elim

theorem Tests.small (T : Tests I O e P x a) (hn : Near fun r => P r ≠ r)
    {p : ℝ → Prop} (hp : Near p) :
    ∀ᶠ s in atTop, ∃ j, (state I O e s).1 = j+1 ∧ p (x j) := by
  have hst : Tendsto x atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨T.zero,.of_forall fun j => (T.interval j).1⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hst.eventually (near_iff.mp (hn.and hp)))
  have hw : Predicate (I (e,N)) ∨ Predicate (O (e,N)) := by
    rw [T.inward,T.outward]
    exact lt_or_gt_of_ne (hN N le_rfl).1
  filter_upwards [covers hw] with s hs
  rcases T.sound s with h | ⟨j,⟨h,_⟩ | ⟨h,_⟩⟩
  · omega
  · rw [h] at hs ⊢
    exact ⟨j,rfl,(hN j (Nat.le_of_lt_succ hs)).2⟩
  · rw [h] at hs ⊢
    exact ⟨j,rfl,(hN j (Nat.le_of_lt_succ hs)).2⟩

/-- Convergence needs no count bound. -/
theorem Tests.limit (T : Tests I O e P x a)
    (hd : (∀ r ∈ Ioo 0 a, P r = r) ∨ Near (fun r => P r ≠ r)) :
    ∀ᶠ s in atTop, Correct (LS P) (LAS P) (predict I O e s) := by
  rcases hd with h|h
  · have hf := T.germ.accumulation (Near.often ⟨a,T.germ.radius,h⟩)
    exact .of_forall fun s => by simp [Correct,T.center h,hf.1,hf.2]
  rcases T.germ.dichotomy h with hin|hout
  · have ha := T.germ.las_iff.mpr hin
    filter_upwards [T.small h hin] with s hs
    obtain ⟨j,hj,hj'⟩ := hs
    rcases T.sound s with h | ⟨k,⟨hk,hk'⟩ | ⟨hk,hk'⟩⟩
    · omega
    · simp [Correct,predict,hk,answer,ha.1,ha]
    · rw [hk] at hj
      have hjk : k = j := Nat.succ.inj hj
      exact (lt_asymm hj' (hjk ▸ hk')).elim
  · have hls : ¬LS P := by
      rw [T.germ.ls_iff,not_often_iff]
      exact hout.imp (fun _ ht => not_le.mpr ht)
    have hla : ¬LAS P := fun h => hls h.1
    filter_upwards [T.small h hout] with s hs
    obtain ⟨j,hj,hj'⟩ := hs
    rcases T.sound s with h | ⟨k,⟨hk,hk'⟩ | ⟨hk,hk'⟩⟩
    · omega
    · rw [hk] at hj
      have hjk : k = j := Nat.succ.inj hj
      exact (lt_asymm hj' (hjk ▸ hk')).elim
    · simp [Correct,predict,hk,answer,hls,hla]

def Changes (g : ℕ → Bool × Bool) : Set ℕ := {n | g n ≠ g (n+1)}

def Switches (I O : Test) (e : ℕ) : Set ℕ :=
  {n | n ∈ Changes (predict I O e) ∧ 0 < (state I O e n).1}

theorem Tests.same_index (T : Tests I O e P x a) {s t : ℕ}
    (he : (state I O e s).1 = (state I O e t).1) :
    predict I O e s = predict I O e t := by
  rcases T.sound s with hs|⟨i,⟨hs,hi⟩|⟨hs,hi⟩⟩
  · simp [predict,answer,← he,hs]
  all_goals
    rcases T.sound t with ht|⟨j,⟨ht,hj⟩|⟨ht,hj⟩⟩
    · rw [hs,ht] at he
      exact (Nat.succ_ne_zero i he).elim
    all_goals
      rw [hs,ht] at he
      have hij : i = j := Nat.succ.inj he
      subst j
      first | exact (lt_asymm hi hj).elim | simp [predict,hs,ht,answer]

theorem Tests.update_strict (T : Tests I O e P x a) {s : ℕ}
    (h : s ∈ Changes (predict I O e)) :
    (state I O e s).1 < (state I O e (s+1)).1 :=
  (mono I O e (Nat.le_succ s)).lt_of_ne fun he => h (T.same_index he)

theorem Tests.switch (T : Tests I O e P x a) (hf : (Fixed P a).Finite)
    {s : ℕ} (hs : s ∈ Switches I O e) :
    ∃ z ∈ Crossing P a, x ((state I O e (s+1)).1 - 1) < z ∧
      z < x ((state I O e s).1 - 1) := by
  have hd := T.update_strict hs.1
  have hp := hs.2
  have hn : predict I O e s ≠ predict I O e (s+1) := hs.1
  rcases T.sound s with hs'|⟨j,⟨hs',hj⟩|⟨hs',hj⟩⟩
  · omega
  all_goals
    rcases T.sound (s+1) with ht|⟨i,⟨ht,hi⟩|⟨ht,hi⟩⟩
    · omega
    all_goals
      simp only [hs',ht,Nat.add_sub_cancel] at hd ⊢
      have hlt : x i < x j := T.smaller (Nat.lt_of_succ_lt_succ hd)
      have hcross := T.germ.crossing_between hf (T.interval i).1 (T.interval j).2 hlt
      have he : (P (x i) < x i ∧ x j < P (x j)) ∨ (x i < P (x i) ∧ P (x j) < x j) := by
        simp [predict,hs',ht,answer] at hn
        all_goals tauto
      obtain ⟨z,hz,hz'⟩ := hcross he
      exact ⟨z,hz',hz⟩

/-- Remark 8.5 at the level of actual section intersections. Strict switches
inject into sign-changing fixed points in strictly decreasing radial order. -/
theorem Tests.nested (T : Tests I O e P x a) (hf : (Fixed P a).Finite) :
    ∃ z : ℕ → ℝ, MapsTo z (Switches I O e) (Crossing P a) ∧
      StrictAntiOn z (Switches I O e) := by
  choose! z hz hz' using fun s hs => T.switch hf (s := s) hs
  refine ⟨z,fun s hs => hz s hs,?_⟩
  intro s hs t ht hst
  have hle := T.smaller.antitone (Nat.sub_le_sub_right (mono I O e (show s+1 ≤ t from hst)) 1)
  exact ((hz' t ht).2.trans_le hle).trans (hz' s hs).1

/-- The bound counts every change in the pair of guesses, including
the possible first change from the center answer. -/
theorem Tests.revisions (T : Tests I O e P x a)
    (hd : (∀ r ∈ Ioo 0 a, P r = r) ∨ (Fixed P a).Finite) :
    (Changes (predict I O e)).Finite ∧
    (Changes (predict I O e)).ncard ≤ 1 + (Crossing P a).ncard := by
  rcases hd with hc|hf
  · have h : Changes (predict I O e) = ∅ := by ext s; simp [Changes,T.center hc]
    simp [h]
  have hcr : (Crossing P a).Finite := hf.subset fun _ h => h.1
  obtain ⟨z,hz,hz'⟩ := T.nested hf
  have hsw := Set.Finite.of_injOn hz hz'.injOn hcr
  have hle := ncard_le_ncard_of_injOn z hz hz'.injOn hcr
  let A := {s | s ∈ Changes (predict I O e) ∧ (state I O e s).1 = 0}
  have ha : A.Subsingleton := fun i hs j ht => by
    rcases lt_trichotomy i j with h|h|h
    · have he := (T.update_strict hs.1).trans_le (mono I O e (Nat.succ_le_of_lt h))
      exact False.elim (Nat.not_lt_zero _ (he.trans_eq ht.2))
    · exact h
    · have he := (T.update_strict ht.1).trans_le (mono I O e (Nat.succ_le_of_lt h))
      exact False.elim (Nat.not_lt_zero _ (he.trans_eq hs.2))
  have := ha.finite.fintype
  have hsub : Changes (predict I O e) ⊆ A ∪ Switches I O e := by
    intro s hs
    rcases Nat.eq_zero_or_pos (state I O e s).1 with h|h
    · exact .inl ⟨hs,h⟩
    · exact .inr ⟨hs,h⟩
  have hfin := ha.finite.union hsw
  exact ⟨hfin.subset hsub,(ncard_le_ncard hsub hfin).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add (ncard_le_one_iff_subsingleton.mpr ha) hle))⟩

/-- Uniformly compile strict sign semidecisions on a sequence of radii
into a pair of primitive recursive predictions. Only promised inputs
must have a shrinking return section and the nonaccumulation property. -/
theorem flow_predictions {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → Evolution E) (D : ℕ → Prop) (P : ℕ → ℝ → ℝ) (a : ℕ → ℝ)
    (x : ℕ → ℕ → ℝ)
    (sectionData : ∀ e, D e → Section (f e) (P e) (a e))
    (interval : ∀ e, D e → ∀ j, x e j ∈ Ioo 0 (a e))
    (smaller : ∀ e, D e → StrictAnti (x e))
    (hz : ∀ e, D e → Tendsto (x e) atTop (𝓝 0))
    (hd : ∀ e, D e → (∀ r ∈ Ioo 0 (a e), P e r = r) ∨ Near fun r => P e r ≠ r)
    {L R : ℕ → ℕ → Prop} (hl : Enumerable L) (hr : Enumerable R)
    (hin : ∀ e, D e → ∀ j, L e j ↔ P e (x e j) < x e j)
    (hout : ∀ e, D e → ∀ j, R e j ↔ x e j < P e (x e j)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      (∀ᶠ n in atTop, Correct (f e).LS (f e).LAS (G e n)) ∧
      ((∀ r ∈ Ioo 0 (a e), P e r = r) ∨ (Fixed (P e) (a e)).Finite →
        (Changes (G e)).Finite ∧
        (Changes (G e)).ncard ≤ 1 + (Crossing (P e) (a e)).ncard) := by
  obtain ⟨I,hi,hI⟩ := bounded_matrix (p := fun a : ℕ × ℕ => L a.1 a.2) hl
  obtain ⟨O,ho,hO⟩ := bounded_matrix (p := fun a : ℕ × ℕ => R a.1 a.2) hr
  refine ⟨predict I O,predict_pr hi ho,fun e he => ?_⟩
  let S := sectionData e he
  have T : Tests I O e (P e) (x e) (a e) :=
    ⟨S.germ, interval e he, smaller e he, hz e he,
      fun j => (hI (e,j)).symm.trans (hin e he j),fun j => (hO (e,j)).symm.trans (hout e he j)⟩
  rw [S.ls_iff,S.las_iff]
  exact ⟨T.limit (hd e he),T.revisions⟩

end Predictor
end Plane.Return
