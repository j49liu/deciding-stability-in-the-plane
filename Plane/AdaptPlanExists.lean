import Plane.AdaptPlan

/-! # Extracting all chart entries from a bounded-depth proof -/
noncomputable section
namespace Plane.Foliate.Adapt
open BlowupJet Eigen

variable {n : ℕ} {X Z : Input → Prop}

private theorem collect {P : ℕ → Plan → Prop}
    (hm : ∀ i L M, L ⊆ M → P i L → P i M)
    (N : ℕ) (h : ∀ i < N, ∃ L, Valid Z L ∧ P i L) :
    ∃ L, Valid Z L ∧ ∀ i < N, P i L := by
  induction N with
  | zero => exact ⟨[],by simp [Valid],by simp⟩
  | succ N ih =>
    obtain ⟨L,hl,hL⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨M,hm',hM⟩ := h N (by omega)
    refine ⟨_,hl.append hm',fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|rfl
    · exact hm i L _ (by simp) (hL i he)
    · exact hm i M _ (by simp) hM

theorem gather {e : ℕ} {R : Bool → ℕ → ChildInput}
    (h : Scan e (fun s a => check s X (R s a)))
    (hi : ∀ p, X p → ∃ L, Valid Z L ∧ Below L n p) :
    ∃ L t, Valid Z L ∧ Fan t e (fun s a => check s (Below L n) (R s a)) := by
  have get (s : Bool) (a : ℕ) (hc : check s X (R s a)) :
      ∃ L, Valid Z L ∧ check s (Below L n) (R s a) := by
    obtain ⟨b,x,hb,hx,hp⟩ := hc
    obtain ⟨L,hL,ht⟩ := hi _ hp
    exact ⟨L,hL,b,x,hb,hx,ht⟩
  have mono (s : Bool) (a : ℕ) {L M : Plan} (hu : L ⊆ M)
      (hh : check s (Below L n) (R s a)) : check s (Below M n) (R s a) :=
    check_mono hh (fun _ hp => hp.mono hu)
  obtain ⟨t,ht,h₀,h₁,hc⟩ := fan_exists h
  obtain ⟨L,hl,hL⟩ := get _ _ h₀
  obtain ⟨M,hm,hM⟩ := get _ _ h₁
  obtain ⟨N,hn,hN⟩ := collect (P := fun i A =>
    check false (Below A n) (R false (t.2.2.1.getD i (0,0)).1))
    (fun _ _ _ => mono _ _) _ (fun i hi => get _ _ (hc i hi))
  refine ⟨_,t,(hl.append hm).append hn,ht,mono _ _ ?_ hL,mono _ _ ?_ hM,
    fun i hi => mono _ _ ?_ (hN i hi)⟩
  all_goals intro x hx; simp [hx]

theorem realize (Z : Input → Prop) (n : ℕ) :
    ∀ p, ((extend Z)^[n] Z) p → ∃ L, Valid Z L ∧ Below L (n+1) p := by
  have leaf (n : ℕ) (p : Input) (hp : Z p) :
      ∃ L, Valid Z L ∧ Below L (n+1) p := by
    let r : Row := (0,p,false,default)
    refine ⟨[r],?_,r,by simp,Nat.zero_lt_succ n,rfl⟩
    intro u hu
    rw [List.mem_singleton] at hu
    subst u
    exact Or.inl ⟨rfl,hp⟩
  induction n with
  | zero => exact leaf 0
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply'] at hp
    rcases hp with h|h
    · exact leaf _ _ h
    obtain ⟨L,t,hl,ht⟩ := gather (R := fun s a => request s (p,a)) h ih
    let r : Row := (n+1,p,true,t)
    have hm : L ⊆ r::L := by simp
    refine ⟨r::L,?_,r,by simp,Nat.lt_succ_self _,rfl⟩
    intro v hv
    rcases List.mem_cons.mp hv with h'|h'
    · subst v
      exact Or.inr ⟨rfl,ht.mono (fun _ _ hq => check_mono hq (fun _ hx => hx.mono hm))⟩
    · exact (hl _ h').mono hm

theorem certificate_exists {e : ℕ} (h : atRoot ((extend Z)^[n] Z) e) :
    ∃ c, Certificate.Valid Z e c := by
  obtain ⟨L,t,hl,ht⟩ := gather (R := fun _ a => (false,false,e,a)) h (realize Z n)
  exact ⟨(n+1,t,L),hl,ht⟩

end Plane.Foliate.Adapt
