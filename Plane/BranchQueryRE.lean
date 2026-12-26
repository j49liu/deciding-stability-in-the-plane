import Plane.BranchQueryTest

/-! # Enumerating decisions of graph formulas -/

noncomputable section
namespace Plane.Branch
open Chain Euler Euler.Net Filter Topology
open Focal.Exact (Known algebraicNames)
open Isolates.Level (read)

variable {α β : Type} [Primcodable α] [Primcodable β]
  {w : α → List β} {P : α → β → Prop}

private theorem item_re (d : β) (hw : Primrec w) (hp : REPred (fun x : α × β => P x.1 x.2)) :
    REPred (fun x : α × ℕ => P x.1 ((w x.1).getD x.2 d)) :=
  Euler.pre hp (Primrec.fst.pair ((Primrec.list_getD d).comp (hw.comp .fst) .snd))

theorem all_list_re (d : β) (hw : Primrec w)
    (hp : REPred (fun x : α × β => P x.1 x.2)) : REPred (fun i => ∀ r ∈ w i, P i r) := by
  apply (enum_all (P := fun i n => P i ((w i).getD n d))
    (Primrec.list_length.comp hw) (item_re d hw hp)).of_eq
  intro i
  constructor
  · intro h r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hr
    simpa only [List.getD_eq_getElem _ _ hn] using h n hn
  intro h n hn
  rw [List.getD_eq_getElem _ _ hn]
  exact h _ (List.getElem_mem hn)

theorem some_list_re (d : β) (hw : Primrec w)
    (hp : REPred (fun x : α × β => P x.1 x.2)) : REPred (fun i => ∃ r ∈ w i, P i r) := by
  have hn := Primrec.nat_lt.comp (Primrec.snd (α := α) (β := ℕ))
    (Primrec.list_length.comp (hw.comp .fst))
  apply (enum_exists (P := fun i n => n < (w i).length ∧ P i ((w i).getD n d))
    (both hn.computablePred.to_re (item_re d hw hp))).of_eq
  intro i
  constructor
  · rintro ⟨n,h,hp⟩
    exact ⟨_,List.getElem_mem h,by simpa only [List.getD_eq_getElem _ _ h] using hp⟩
  rintro ⟨r,hr,hp⟩
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨n,hn,by rwa [List.getD_eq_getElem _ _ hn]⟩

variable {e a : α → ℕ} {A B : α → Poly} {Q : α → Query}

theorem signed_re (he : Primrec e) (hA : Primrec A) (hB : Primrec B)
    (ha : Primrec a) (s t : Bool) :
    REPred (fun i => Signed (e i) (A i) (B i) (a i) s t) := by
  unfold Signed
  apply enum_exists
  apply both
  · apply enum_all Primrec.snd
    apply enum_exists
    have hz := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst (α := (α × ℕ) × ℕ) (β := ℕ)))
    exact both (hit_re (he.comp hz) (hA.comp hz) (hB.comp hz) (ha.comp hz)
      (Primrec.snd.comp .fst) .snd) ((Known.code algebraicNames .snd).eq_re (Known.zero _))
  apply enum_exists
  have hz := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hn := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  apply both (hit_re (he.comp hz) (hA.comp hz) (hB.comp hz) (ha.comp hz) hn .snd)
  exact (Known.zero _).lt_re ((Foliate.Curve.sign_known (.const t)).mul
    (((Foliate.Curve.sign_known (.const s)).pow hn).mul (Known.code _ .snd)))

theorem atomTest_re {p : α → Poly × Bool} (he : Primrec e) (hA : Primrec A)
    (ha : Primrec a) (hp : Primrec p) (s b : Bool) :
    REPred (fun i => AtomTest (e i) (A i) (a i) (p i) s b) := by
  have hx := Primrec.fst.comp hp
  have ht (q : Bool) := (Primrec.eq.comp (Primrec.snd.comp hp) (.const q)).computablePred.to_re
  have hh := accept_re he hA hx ha (tangent_pr he hA)
  cases b
  · exact either (both (ht true) (either (signed_re he hA hx ha s true) hh))
      (both (ht false) (reject_re he hA hx ha))
  exact either (both (ht true) (signed_re he hA hx ha s false)) (both (ht false) hh)

theorem sideTest_re (he : Primrec e) (hA : Primrec A) (ha : Primrec a) (hQ : Primrec Q)
    (s b : Bool) : REPred (fun i => SideTest (e i) (A i) (a i) (Q i) s b) := by
  have hz := Primrec.fst.comp
    (Primrec.fst (α := α × List (Poly × Bool)) (β := Poly × Bool))
  have hh (r : Bool) := atomTest_re (he.comp hz) (hA.comp hz) (ha.comp hz) .snd s r
  cases b
  · simp only [SideTest]
    apply all_list_re [] hQ
    apply some_list_re ([],false) .snd
    exact hh false
  simp only [SideTest]
  apply some_list_re [] hQ
  apply all_list_re ([],false) .snd
  exact hh true

theorem queryTest_re (he : Primrec e) (hA : Primrec A) (ha : Primrec a)
    (hQ : Primrec Q) (b : Bool) :
    REPred (fun i => QueryTest (e i) (A i) (a i) (Q i) b) := by
  cases b
  · exact both (sideTest_re he hA ha hQ false false) (sideTest_re he hA ha hQ true false)
  exact either (sideTest_re he hA ha hQ false true) (sideTest_re he hA ha hQ true true)

/-- The procedure needs only the chain and polynomial data. The implicit
function and the analytic unit are confined to the hypotheses. -/
theorem side_decides {D : ℕ → Prop} {e a : ℕ → ℕ} {A : ℕ → Poly} {Q : ℕ → Query}
    {v : ℕ → ℕ → Pt → ℝ} {P : ℕ → Pt → ℝ} {ψ : ℕ → ℝ → ℝ}
    (he : Primrec e) (hA : Primrec A) (ha : Primrec a) (hQ : Primrec Q)
    (h : ∀ i, D i → Chart (e i) (A i) (a i) (v i) (P i) (ψ i)) (s : Bool) :
    Search.DecidesOn D (fun i => ∀ᶠ t in 𝓝[>] (0:ℝ),
      Holds (atPoint (v i) (path (ψ i) (BlowupJet.sign s * t))) (Q i)) := by
  apply Search.race (sideTest_re he hA ha hQ s true) (sideTest_re he hA ha hQ s false)
  intro i hi
  have hh := (h i hi).side (Q i) s
  constructor
  · constructor
    · intro hy
      exact hh.mono fun _ hx => hx.1.mp hy
    intro hy
    obtain ⟨x,hx,hx'⟩ := (hh.and hy).exists
    exact hx.1.mpr hx'
  constructor
  · intro hn hy
    obtain ⟨x,hx,hx'⟩ := (hh.and hy).exists
    exact hx.2.mp hn hx'
  intro hn
  by_contra hy
  apply hn
  filter_upwards [hh] with x hx
  exact by_contra fun hv => hy (hx.2.mpr hv)

end Plane.Branch
