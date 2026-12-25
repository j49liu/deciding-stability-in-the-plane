import Plane.ReturnHyperbolic

/-!
# Bounded orbits on a global section

A positive crossing forces two distinct fixed points when the section
has inward drift near zero and every forward orbit is bounded.
-/
namespace Plane.Return
open Filter Set Topology

structure Global (P : ℝ → ℝ) : Prop where
  positive : MapsTo P (Ioi 0) (Ioi 0)
  mono : StrictMonoOn P (Ioi 0)
  cont : ContinuousOn P (Ioi 0)

namespace Global

variable {P : ℝ → ℝ} {x : ℝ} (g : Global P)
include g

theorem germ {a : ℝ} (ha : 0 < a) : Germ P a :=
  ⟨ha,fun _ hr => g.positive hr.1,g.mono.mono Ioo_subset_Ioi_self,g.cont.mono Ioo_subset_Ioi_self⟩

theorem iterate_mono (n : ℕ) : StrictMonoOn (P^[n]) (Ioi 0) := by
  induction n with
  | zero => exact strictMono_id.strictMonoOn _
  | succ n ih =>
    rw [Function.iterate_succ']
    exact g.mono.comp ih (g.positive.iterate n)

theorem no_higher_period {n : ℕ} (hn : 0 < n) (hx : 0 < x) :
    P^[n] x = x ↔ P x = x := by
  constructor
  · intro he
    rcases lt_trichotomy (P x) x with h|h|h
    · have hl : StrictAnti (fun n : ℕ => P^[n] x) := by
        apply strictAnti_nat_of_succ_lt
        intro n
        rw [Function.iterate_succ_apply]
        exact g.iterate_mono n (g.positive hx) hx h
      exact ((hl hn).ne he).elim
    · exact h
    · have hl : StrictMono (fun n : ℕ => P^[n] x) := by
        apply strictMono_nat_of_lt_succ
        intro n
        rw [Function.iterate_succ_apply]
        exact g.iterate_mono n hx (g.positive hx) h
      exact ((hl hn).ne' he).elim
  · exact fun h => Function.iterate_fixed h n

theorem bounded_outward (hx : 0 < x) (ho : x < P x)
    (hb : BddAbove (range (fun n : ℕ => P^[n] x))) :
    ∃ y, x < y ∧ P y = y := by
  let s (n : ℕ) := P^[n] x
  have hm : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold s
    rw [Function.iterate_succ_apply]
    exact g.iterate_mono n hx (g.positive hx) ho
  have ht := tendsto_atTop_ciSup hm.monotone hb
  have hy : x < ⨆ n, s n := ho.trans_le (hm.monotone.ge_of_tendsto ht 1)
  refine ⟨_,hy,?_⟩
  exact (g.germ (show 0 < (⨆ n, s n) + 1 by linarith)).fixed_of_limit
    ⟨hx.trans hy,by linarith⟩ (r := x) ht

theorem two_fixed_points (hs : LAS P)
    (hb : ∀ y, 0 < y → BddAbove (range (fun n : ℕ => P^[n] y)))
    (hx : 0 < x) (hf : P x = x) (hh : Hyperbolic P x) :
    ∃ y z, 0 < y ∧ y < z ∧ P y = y ∧ P z = z := by
  have hc := (hh.crossing (a := x+1) ⟨⟨hx,by linarith⟩,hf⟩).2.2
  obtain ⟨r,hr,ho⟩ := mem_closure_iff.mp hc (Ioi 0) isOpen_Ioi hx
  obtain ⟨z,hz,hz'⟩ := g.bounded_outward hr ho (hb r hr)
  obtain ⟨s,hs',hl⟩ := ((g.germ hx).las_iff.mp hs).often r hr
  have hsub : Icc s r ⊆ Ioi 0 := fun _ h => hs'.1.trans_le h.1
  obtain ⟨y,hy,hy'⟩ := isPreconnected_Icc.intermediate_value₂
    (left_mem_Icc.mpr hs'.2.le) (right_mem_Icc.mpr hs'.2.le)
    (g.cont.mono hsub) continuousOn_id hl.le (show r < P r from ho).le
  exact ⟨y,z,hsub hy,hy.2.trans_lt hz,hy',hz'⟩


def Bracket (P : ℝ → ℝ) (q r : ℚ) : Prop :=
  0 < (q : ℝ) ∧ 0 < (r : ℝ) ∧ P q < q ∧ (r : ℝ) < P r

theorem bracket {U : Set ℝ} (hu : U ∈ 𝓝 x)
    (hx : 0 < x) (hf : P x = x) (hh : Hyperbolic P x) :
    ∃ q r : ℚ, Bracket P q r ∧ uIcc (q : ℝ) (r : ℝ) ⊆ U := by
  have hc := hh.crossing (a := x+1) ⟨⟨hx,by linarith⟩,hf⟩
  obtain ⟨l,u,hl,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hu (isOpen_Ioi.mem_nhds hx))
  have ht (y : ℝ) (hy : y ∈ Ioo l u) :=
    (g.cont.continuousAt (isOpen_Ioi.mem_nhds (hs hy).2)).tendsto
  obtain ⟨s,hs',hs''⟩ := mem_closure_iff.mp hc.2.1 _ isOpen_Ioo hl
  obtain ⟨t,ht',ht''⟩ := mem_closure_iff.mp hc.2.2 _ isOpen_Ioo hl
  obtain ⟨A,hA,hA',hA''⟩ := mem_nhds_iff.mp ((isOpen_Ioo.eventually_mem hs').and
    ((ht _ hs').eventually_lt tendsto_id (show P s < s from hs'')))
  obtain ⟨B,hB,hB',hB''⟩ := mem_nhds_iff.mp ((isOpen_Ioo.eventually_mem ht').and
    (tendsto_id.eventually_lt (ht _ ht') (show t < P t from ht'')))
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open hA' ⟨s,hA''⟩
  obtain ⟨r,hr⟩ := Rat.denseRange_cast.exists_mem_open hB' ⟨t,hB''⟩
  have hq' := hA hq
  have hr' := hB hr
  exact ⟨q,r,⟨(hs hq'.1).2,(hs hr'.1).2,hq'.2,hr'.2⟩,
    fun _ h => (hs (ordConnected_Ioo.uIcc_subset hq'.1 hr'.1 h)).1⟩

/-- k distinct hyperbolic fixed points have disjoint rational certificates.
Conversely each certificate contributes a distinct positive fixed point. -/
theorem brackets_iff (hh : ∀ x, 0 < x → P x = x → Hyperbolic P x) (k : ℕ) :
    (∃ z : Fin k → ℝ, Function.Injective z ∧ ∀ i, 0 < z i ∧ P (z i) = z i) ↔
    ∃ q r : Fin k → ℚ, (∀ i, Bracket P (q i) (r i)) ∧
      Pairwise fun i j => Disjoint (uIcc (q i : ℝ) (r i : ℝ)) (uIcc (q j : ℝ) (r j : ℝ)) := by
  constructor
  · rintro ⟨z,hinj,hz⟩
    obtain ⟨U,hU,hd⟩ := (finite_range z).t2_separation
    choose q r hq hr using fun i => g.bracket
      ((hU (z i)).2.mem_nhds (hU (z i)).1) (hz i).1 (hz i).2 (hh _ (hz i).1 (hz i).2)
    refine ⟨q,r,hq,fun i j hne => ?_⟩
    exact (hd (mem_range_self i) (mem_range_self j) (hinj.ne hne)).mono (hr i) (hr j)
  · rintro ⟨q,r,hq,hd⟩
    have hsub (i : Fin k) : uIcc (q i : ℝ) (r i : ℝ) ⊆ Ioi 0 :=
      ordConnected_Ioi.uIcc_subset (hq i).1 (hq i).2.1
    choose z hz hz' using fun i => isPreconnected_uIcc.intermediate_value₂
      left_mem_uIcc right_mem_uIcc (g.cont.mono (hsub i)) continuousOn_id
      (hq i).2.2.1.le (hq i).2.2.2.le
    refine ⟨z,fun i j he => by_contra fun hn => ?_,fun i => ⟨hsub i (hz i),hz' i⟩⟩
    exact disjoint_left.mp (hd hn) (hz i) (he.symm ▸ hz j)

end Global
end Plane.Return
