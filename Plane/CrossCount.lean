import Plane.CrossComplete

/-! # Exact cardinality of the invariant circles -/
noncomputable section
namespace Plane.Cross
open Set Scalar

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H) (e : ℕ)

include h

theorem circle_bijection :
    Nonempty (({n | U e n} × Bool) ≃ circles (outside H e)) := by
  obtain ⟨B,hb,hpair,hu,_⟩ := h.roots
  choose a b hab he using fun i : {n | U e n} => hpair e i i.2
  let f (i : {n | U e n}) (s : Bool) := if s then a i else b i
  have hf (i : {n | U e n}) (s : Bool) : B e i (f i s) := by
    rw [he]
    cases s <;> simp [f]
  let F (p : {n | U e n} × Bool) : circles (outside H e) :=
    ⟨f p.1 p.2, (circle_iff h e _).mpr ((hb e _).mpr ⟨p.1,p.1.2,hf p.1 p.2⟩)⟩
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ hst
    have hh : f i s = f j t := congrArg Subtype.val hst
    have hi : i = j := Subtype.ext (hu e i j _ (hf i s) (hh.symm ▸ hf j t))
    subst j
    cases s <;> cases t <;> simp [f,(hab i).ne,(hab i).ne'] at hh ⊢
  · rintro ⟨t,ht⟩
    obtain ⟨i,hi,hB⟩ := (hb e _).mp ((circle_iff h e _).mp ht)
    rcases (he ⟨i,hi⟩ t).mp hB with h₁ | h₂
    · exact ⟨(⟨i,hi⟩,true),Subtype.ext h₁.symm⟩
    · exact ⟨(⟨i,hi⟩,false),Subtype.ext h₂.symm⟩

theorem circle_count :
    (circles (outside H e)).encard = 2 * ({n | U e n} : Set ℕ).encard := by
  obtain ⟨eq⟩ := circle_bijection h e
  change ENat.card (circles (outside H e)) = _
  rw [← ENat.card_congr eq,ENat.card_prod]
  simp [mul_comm]

end Plane.Cross
