import Plane.TaylorJumpDefs
import Plane.ProbeEither

/-! # Combining finite lists of negative halting certificates -/

namespace Plane.Jump
open Scalar

variable {α β : Type} [Primcodable α] {P Q : α → Prop}

theorem Safe.append {w u : List ℕ} (hw : Safe w) (hu : Safe u) : Safe (w ++ u) := by
  intro n hn
  exact (List.mem_append.mp hn).elim (hw n) (hu n)

theorem Semi.of_re (h : REPred P) : Semi P := by
  refine ⟨fun _ => P,Euler.pre h .snd,fun _ _ _ _ => id,fun x => ?_⟩
  exact ⟨fun hp => ⟨[],by simp [Safe],hp⟩,fun ⟨_,_,hp⟩ => hp⟩

theorem Semi.of_not_re (h : REPred P) : Semi (fun x => ¬ P x) := by
  obtain ⟨b,hb,he⟩ := bounded_matrix h
  refine ⟨fun w x => b x ∈ w,?_,fun _ _ hu _ hx => hu hx,fun x => ?_⟩
  · apply (Primrec.eq.exists_mem_list.comp .fst (hb.comp .snd)).computablePred.to_re.of_eq
    intro p
    simp
  simp only [he]
  refine ⟨fun hn => ⟨[b x],?_,by simp⟩,fun ⟨w,hw,hx⟩ => hw _ hx⟩
  simpa [Safe] using hn

theorem Semi.of_eq (h : Semi P) (he : ∀ x, P x ↔ Q x) : Semi Q :=
  (funext fun x => propext (he x) : P = Q) ▸ h

theorem Semi.pre [Primcodable β] {P : β → Prop} {f : α → β}
    (h : Semi P) (hf : Primrec f) : Semi (fun x => P (f x)) := by
  obtain ⟨R,hr,hm,he⟩ := h
  exact ⟨fun w x => R w (f x),Euler.pre hr (.pair .fst (hf.comp .snd)),
    fun w u hu x => hm w u hu (f x),fun x => he (f x)⟩

theorem Semi.both (hp : Semi P) (hq : Semi Q) : Semi (fun x => P x ∧ Q x) := by
  obtain ⟨R,hr,hm,he⟩ := hp
  obtain ⟨S,hs,hn,hf⟩ := hq
  refine ⟨fun w x => R w x ∧ S w x,Euler.both hr hs,
    fun w u hu x h => ⟨hm w u hu x h.1,hn w u hu x h.2⟩,fun x => ?_⟩
  simp only [he,hf]
  constructor
  · rintro ⟨⟨w,hw,hx⟩,u,hu,hy⟩
    exact ⟨w ++ u,hw.append hu,hm w _ (fun _ h => List.mem_append.mpr (.inl h)) x hx,
      hn u _ (fun _ h => List.mem_append.mpr (.inr h)) x hy⟩
  rintro ⟨w,hw,hx,hy⟩
  exact ⟨⟨w,hw,hx⟩,w,hw,hy⟩

theorem Semi.either (hp : Semi P) (hq : Semi Q) : Semi (fun x => P x ∨ Q x) := by
  obtain ⟨R,hr,hm,he⟩ := hp
  obtain ⟨S,hs,hn,hf⟩ := hq
  refine ⟨fun w x => R w x ∨ S w x,Euler.either hr hs,
    fun w u hu x h => h.imp (hm w u hu x) (hn w u hu x),fun x => ?_⟩
  simp only [he,hf]
  constructor
  · rintro (⟨w,hw,hx⟩|⟨w,hw,hx⟩)
    · exact ⟨w,hw,.inl hx⟩
    exact ⟨w,hw,.inr hx⟩
  rintro ⟨w,hw,hx|hx⟩
  · exact .inl ⟨w,hw,hx⟩
  exact .inr ⟨w,hw,hx⟩

theorem Semi.exists [Denumerable β] {P : α → β → Prop}
    (h : Semi (fun p : α × β => P p.1 p.2)) : Semi (fun x => ∃ y, P x y) := by
  obtain ⟨R,hr,hm,he⟩ := h
  refine ⟨fun w x => ∃ y, R w (x,y),?_,?_,fun x => ?_⟩
  · apply Euler.enum_exists
    exact Euler.pre hr ((Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair .snd))
  · rintro w u hu x ⟨y,hy⟩
    exact ⟨y,hm w u hu _ hy⟩
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨w,hw,hr⟩ := (he (x,y)).mp hy
    exact ⟨w,hw,y,hr⟩
  rintro ⟨w,hw,y,hr⟩
  exact ⟨y,(he (x,y)).mpr ⟨w,hw,hr⟩⟩

theorem Semi.all {N : α → ℕ} {P : α → ℕ → Prop} (hn : Primrec N)
    (h : Semi (fun p : α × ℕ => P p.1 p.2)) : Semi (fun x => ∀ i < N x, P x i) := by
  obtain ⟨R,hr,hm,he⟩ := h
  refine ⟨fun w x => ∀ i < N x, R w (x,i),?_,
    fun w u hu x h i hi => hm w u hu _ (h i hi),fun x => ?_⟩
  · apply Euler.enum_all (hn.comp .snd)
    exact Euler.pre hr ((Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair .snd))
  constructor
  · dsimp only
    generalize N x = n
    induction n with
    | zero => exact fun _ => ⟨[],by simp [Safe],by simp⟩
    | succ n ih =>
      intro h
      obtain ⟨w,hw,hr⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      obtain ⟨u,hu,hs⟩ := (he (x,n)).mp (h n n.lt_succ_self)
      refine ⟨w ++ u,hw.append hu,fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|rfl
      · exact hm w _ (fun _ h => List.mem_append.mpr (.inl h)) _ (hr i ht)
      exact hm u _ (fun _ h => List.mem_append.mpr (.inr h)) _ hs
  rintro ⟨w,hw,hr⟩ i hi
  exact (he (x,i)).mpr ⟨w,hw,hr i hi⟩

end Plane.Jump
