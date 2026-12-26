import Plane.SlitSeedTest

/-! # Select an exact rational output by finite machine traces -/
noncomputable section
namespace Plane.Slit
open Euler Euler.Net Probe Scalar Numeric Machine Denumerable Encodable

theorem test_search {α : Type} [Primcodable α] [Inhabited α] {D : ℕ → Prop} {P : ℕ × α → Prop}
    (hp : REPred P) (hd : ∀ e, D e → ∃ k, P (e,k)) :
    ∃ (w : ℕ → α) (T : ℕ → ℕ → Prop), Primrec w ∧ PrimrecRel T ∧
      (∀ e, D e → ∃ n, T e n) ∧ ∀ e n, T e n → P (e,w n) := by
  classical
  obtain ⟨b,hb,he⟩ := bounded_matrix hp
  let dec (n : ℕ) := (decode (α := α × ℕ) n).getD default
  have hd' : Primrec dec := Primrec.option_getD.comp .decode (.const _)
  let w (n : ℕ) := (dec n).1
  let T (e n : ℕ) := BoundedTrace (b (e,w n)) (dec n).2
  have hw : Primrec w := Primrec.fst.comp hd'
  have hpair : Primrec (fun p : ℕ × ℕ => (p.1,w p.2)) := Primrec.fst.pair (hw.comp .snd)
  have htime : Primrec (fun p : ℕ × ℕ => (dec p.2).2) :=
    Primrec.snd.comp (hd'.comp .snd)
  have ht : PrimrecRel T := boundedTrace_primrecRel.comp (hb.comp hpair) htime
  have hT (e : ℕ) (h : D e) : ∃ n, T e n := by
    obtain ⟨k,hk⟩ := hd e h
    obtain ⟨n,hn⟩ := (predicate_iff_exists_bound _).mp ((he _).mp hk)
    exact ⟨encode (k,n),by simpa [T,w,dec] using hn⟩
  exact ⟨w,T,hw,ht,hT,fun _ _ h => (he _).mpr (boundedTrace_sound h)⟩

theorem minimal {D : ℕ → Prop} {T : ℕ → ℕ → Prop} (ht : PrimrecRel T)
    (hT : ∀ e, D e → ∃ n, T e n) :
    ∃ m : ℕ → ℕ, (∀ e, D e → T e (m e)) ∧ ∃ A : ℕ × ℕ → Prop, REPred A ∧
      ∀ e, D e → ∀ n, A (e,n) ↔ n = m e := by
  classical
  let m e := if h : D e then Nat.find (hT e h) else 0
  let First (e n : ℕ) := T e n ∧ ∀ i < n, ¬T e i
  have hm : REPred (fun p : ℕ × ℕ => First p.1 p.2) :=
    both ht.computablePred.to_re (enum_all (P := fun p : ℕ × ℕ => fun i => ¬T p.1 i) .snd
      (Euler.pre (P := fun z : ℕ × ℕ => ¬T z.1 z.2) ht.computablePred.not.to_re ((Primrec.fst.comp .fst).pair .snd)))
  have hm' (e : ℕ) (h : D e) : First e (m e) := by
    rw [show m e = Nat.find (hT e h) by simp [m,h]]
    exact ⟨Nat.find_spec _,fun _ hi => Nat.find_min _ hi⟩
  refine ⟨m,fun e h => (hm' e h).1,_,hm,fun e h n => ⟨?_,fun hn => hn.symm ▸ hm' e h⟩⟩
  intro hn
  rcases lt_trichotomy n (m e) with hh|hh|hh
  · exact ((hm' e h).2 n hh hn.1).elim
  · exact hh
  exact (hn.2 _ hh (hm' e h).1).elim

/-- A c.e. search with possibly many witnesses supplies a single computable
rational value wherever the search is known to succeed. -/
theorem select {α : Type} [Primcodable α] [Inhabited α] {D : ℕ → Prop} {P : ℕ × α → Prop}
    (hp : REPred P) (hd : ∀ e, D e → ∃ k, P (e,k)) {q : α → QCode} (hq : Primrec q) :
    ∃ k : ℕ → α, (∀ e, D e → P (e,k e)) ∧
      Known (UnitDomain D) (fun e _ => val (q (k e))) := by
  obtain ⟨w,T,hw,ht,hT,hs⟩ := test_search hp hd
  obtain ⟨m,hm',A,hm,ha⟩ := minimal ht hT
  refine ⟨fun e => w (m e),fun e h => hs e _ (hm' e h),?_⟩
  let B (p : ℕ × ℕ) : Box := (q (w p.2),natQ 0,true)
  have hB : Primrec B := (hq.comp (hw.comp .snd)).pair (.const _)
  refine Known.approx (A := fun e n _ => A (e,n)) (Tested.const hm) hB ?_ ?_
  · intro e _ h n hn
    simp [Box.Contains,B,(ha e h.1 n).mp hn]
  intro e _ h ε hε
  exact ⟨m e,(ha e h.1 _).mpr rfl,by simpa [B] using hε⟩

end Plane.Slit
