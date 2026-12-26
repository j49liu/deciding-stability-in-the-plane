import Plane.TaylorJumpRules
import Plane.GermPredictor

/-!
# One limit for two searches relative to the halting problem

At stage t we compare the lists with codes at most t whose positive
tests have succeeded and whose negative claims have survived t steps.
A correct list eventually stays eligible. All smaller incorrect lists
are eventually excluded, so no bound on the list lengths is needed.
-/

namespace Plane.Jump
open Scalar Machine Denumerable Encodable Filter

private abbrev Program := List ℕ × ℕ → ℕ

private def hit (b : Program) (n : ℕ) (p : ℕ × ℕ) :=
  BoundedTrace (b (ofNat (List ℕ) n,p.1)) p.2 ∧
    ∀ i ∈ ofNat (List ℕ) n, ¬ BoundedTrace i p.2

private def prefer (b c : Program) (p : ℕ × ℕ) :=
  ∃ n ∈ List.range (p.2+1), hit b n p ∧ ∀ m ∈ List.range (n+1), ¬ hit c m p

variable {b c : Program} {e : ℕ}

private theorem hit_pr (hb : Primrec b) : PrimrecRel (hit b) := by
  have ha : PrimrecRel (fun i t : ℕ => ¬ BoundedTrace i t) :=
    PrimrecPred.not boundedTrace_primrecRel
  have hw := (Primrec.ofNat (List ℕ)).comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
  have ht := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
  exact PrimrecPred.and
    (boundedTrace_primrecRel.comp (hb.comp (hw.pair (Primrec.fst.comp .snd))) ht)
    (ha.forall_mem_list.comp hw ht)

private theorem prefer_pr (hb : Primrec b) (hc : Primrec c) : PrimrecPred (prefer b c) := by
  have hn : PrimrecRel (fun m p => ¬ hit c m p) := PrimrecPred.not (hit_pr hc)
  have hh : PrimrecRel (fun n p => hit b n p ∧ ∀ m ∈ List.range (n+1), ¬ hit c m p) :=
    PrimrecPred.and (hit_pr hb)
      (hn.forall_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp .fst)) .snd)
  exact hh.exists_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp .snd)) .id

private def accepted (b : Program) (e : ℕ) := ∃ w, Safe w ∧ Predicate (b (w,e))

private theorem persistent (h : accepted b e) :
    ∃ n, ∀ᶠ t in atTop, hit b n (e,t) := by
  obtain ⟨w,hw,hb⟩ := h
  obtain ⟨s,hs⟩ := (predicate_iff_exists_bound _).mp hb
  refine ⟨encode w,?_⟩
  filter_upwards [eventually_ge_atTop s] with t ht
  simp only [hit,ofNat_encode]
  exact ⟨boundedTrace_mono ht hs,fun i hi hn => hw i hi (boundedTrace_sound hn)⟩

private theorem discarded (h : ¬ accepted b e) (n : ℕ) :
    ∀ᶠ t in atTop, ¬ hit b n (e,t) := by
  let w := ofNat (List ℕ) n
  by_cases hw : Safe w
  · exact Eventually.of_forall fun _ hh => h ⟨w,hw,boundedTrace_sound hh.1⟩
  unfold Safe at hw
  push Not at hw
  obtain ⟨i,hi,hp⟩ := hw
  obtain ⟨s,hs⟩ := (predicate_iff_exists_bound _).mp hp
  filter_upwards [eventually_ge_atTop s] with t ht hh
  exact hh.2 i hi (boundedTrace_mono ht hs)

private theorem rejected_below (h : ¬ accepted b e) (n : ℕ) :
    ∀ᶠ t in atTop, ∀ m ∈ List.range (n+1), ¬ hit b m (e,t) :=
  (eventually_all_finite (List.finite_toSet (List.range (n+1)))).mpr
    fun m _ => discarded h m

private theorem wins (h : accepted b e) (hn : ¬ accepted c e) :
    ∀ᶠ t in atTop, prefer b c (e,t) := by
  obtain ⟨n,hh⟩ := persistent h
  filter_upwards [hh,rejected_below hn n,eventually_ge_atTop n] with t ht hv hle
  exact ⟨n,List.mem_range.mpr (Nat.lt_succ_of_le hle),ht,hv⟩

private theorem loses (hn : ¬ accepted b e) (h : accepted c e) :
    ∀ᶠ t in atTop, ¬ prefer b c (e,t) := by
  obtain ⟨m,hh⟩ := persistent h
  filter_upwards [hh,rejected_below hn m] with t ht hv
  rintro ⟨n,_,hy,hz⟩
  rcases le_total m n with hle|hle
  · exact hz m (List.mem_range.mpr (Nat.lt_succ_of_le hle)) ht
  exact hv n (List.mem_range.mpr (Nat.lt_succ_of_le hle)) hy

variable {D P : ℕ → Prop}

private theorem program (h : Upper Semi D P) :
    ∃ b : Program, Primrec b ∧ ∀ e, D e → (accepted b e ↔ P e) := by
  obtain ⟨Q,⟨R,hr,_,hs⟩,he⟩ := h
  obtain ⟨b,hb,ht⟩ := bounded_matrix hr
  refine ⟨b,hb,fun e hd => ?_⟩
  rw [← he e hd,hs]
  apply exists_congr
  intro w
  exact and_congr Iff.rfl (ht (w,e)).symm

theorem test (h : Upper Semi D P) (hn : Upper Semi D (fun x => ¬ P x)) :
    AlgebraicSeries.Guess.Test D P := by
  classical
  obtain ⟨b,hb,he⟩ := program h
  obtain ⟨c,hc,hf⟩ := program hn
  refine ⟨fun e t => if prefer b c (e,t) then true else false,
    Primrec.ite (prefer_pr hb hc) (.const true) (.const false),fun e hd => ?_⟩
  by_cases hp : P e
  · filter_upwards [wins ((he e hd).mpr hp) (mt (hf e hd).mp (not_not.mpr hp))] with t ht
    simp [ht,hp]
  filter_upwards [loses (mt (he e hd).mp hp) ((hf e hd).mpr hp)] with t ht
  simp [ht,hp]

end Plane.Jump
