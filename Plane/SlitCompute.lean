import Plane.SlitClockTest
import Plane.SlitUpper

/-!
# Uniform evaluation of the return map and return time

A radius can be a real input given by approximations. Enumerate open
rational intervals containing that input on which a single time bracket
is valid. The mesh test covers the entire closed interval of radii.
Once the time is known, evaluation of the partial flow gives the return
point, whose coordinate is the value of the map.
-/

noncomputable section
namespace Plane.Slit
open Probe Euler Euler.Net Set Filter Topology Scalar Numeric

namespace Clock

def enclosure (q : Code) : Box := (q.2.2.1,subQ q.2.2.2 q.2.2.1,true)

theorem enclosure_pr : Primrec enclosure := by
  have h : Primrec (fun q : Code => q.2.2) := Primrec.snd.comp .snd
  have hm := Primrec.fst.comp h
  exact hm.pair ((subQ_pr.comp (Primrec.snd.comp h) hm).pair (.const true))

theorem narrow {f : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {r T y ε : ℝ}
    (D : Data f F v r T y) (hc : Continuous F) (hd : f.Solves F) (hε : 0 < ε) :
    ∃ q : Code, (ordered q ∧ ∀ z ∈ Icc (lo q) (hi q), Valid f F v z q.2) ∧
      r ∈ Ioo (lo q) (hi q) ∧ val (enclosure q).2.1 < ε := by
  obtain ⟨q,hq,hh⟩ := short D hc hd hε
  obtain ⟨a,b,hr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨l,hal,hl⟩ := exists_rat_btwn hr.1
  obtain ⟨u,hu,hub⟩ := exists_rat_btwn hr.2
  let p : Code := ((Window.ofRat l,Window.ofRat u),q)
  have he : lo p = l ∧ hi p = u := by
    simp only [lo,hi,p,← Window.coe_toRat,Window.toRat_ofRat,and_self]
  have h := hh.self_of_nhds
  refine ⟨p,⟨⟨by rw [he.1,he.2];exact hl.trans hu,h.1,h.2.1,h.2.2.1.1⟩,?_⟩,
    by rw [he.1,he.2];exact ⟨hl,hu⟩,?_⟩
  · intro z hz
    rw [he.1,he.2] at hz
    exact hsub (show z ∈ Ioo a b from ⟨hal.trans_le hz.1,hz.2.trans_lt hub⟩)
  simpa only [enclosure,p,sub_val,left,right] using hq

variable {D : ℕ → Prop} {d : Region ℕ} {f : ℕ → Evolution ℂ}
    {F : ℕ → ℂ → ℂ} {v : ℕ → ℂ} {r τ P : ℕ → Pt → ℝ}

theorem constant {u : ℕ → ℝ} (h : Known (UnitDomain D) (fun i _ => u i))
    (hd : ∀ i x, d i x → D i) : Known d (fun i _ => u i) := by
  obtain ⟨A,hA,he⟩ := Tested.compact (p := fun z : ℕ × QCode × QCode => D z.1) h
  apply (Tested.const hA).iff
  intro z x hx
  rw [he _ (hd _ x hx)]
  exact ⟨fun H => H 0 (by simp),fun H _ _ => H⟩

theorem evaluate (s : System (fun i _ => D i) f F)
    (hv : K (UnitDomain D) (fun i _ => v i)) (hr : Known d r)
    (hd : ∀ i x, d i x → D i)
    (hc : ∀ i x, d i x → Data (f i) (F i) (v i) (r i x) (τ i x) (P i x)) :
    Known d τ ∧ Known d P := by
  obtain ⟨A,hA,he⟩ := enumerate (s.weaken fun _ _ h => h.1) hv
  let H (i : ℕ) (q : Code) (x : Pt) := A (i,q) ∧ r i x ∈ Ioo (lo q) (hi q)
  have ht : Tested (fun z : ℕ × Code => d z.1) (fun z x => H z.1 z.2 x) := by
    have hr' := hr.precomp (Primrec.fst (β := Code))
    have hq := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := Code))
    have hl : Known (fun z : ℕ × Code => d z.1) (fun z _ => lo z.2) :=
      Known.const (Primrec.fst.comp hq)
    have hu : Known (fun z : ℕ × Code => d z.1) (fun z _ => hi z.2) :=
      Known.const (Primrec.snd.comp hq)
    exact (Tested.const hA).and ((hl.lt hr').and (hr'.lt hu))
  have hτ : Known d τ := by
    refine Known.approx (A := H) ht (enclosure_pr.comp .snd) ?_ ?_
    · intro i x hx q h
      have hi := hd i x hx
      have hq := ((he i hi q).mp h.1).2 _ (Ioo_subset_Icc_self h.2)
      have hbound := bound (hc i x hx) (s.solves i hi) hq
      simp only [Box.Contains,enclosure,sub_val]
      change |τ i x - left q.2| ≤ right q.2 - left q.2
      rw [abs_of_nonneg (sub_nonneg.mpr hbound.1)]
      exact sub_le_sub hbound.2 le_rfl
    intro i x hx ε hε
    have hi := hd i x hx
    obtain ⟨q,hq,hm,hu⟩ := narrow (hc i x hx) (s.continuous i hi) (s.solves i hi) hε
    exact ⟨q,⟨(he i hi q).mpr hq,hm⟩,hu⟩
  refine ⟨hτ,?_⟩
  have hv' : K d (fun i _ => v i) := ⟨constant hv.1 hd,constant hv.2 hd⟩
  obtain ⟨_,hz⟩ := (s.weaken hd).run (hr.complex.mul hv') hτ (fun i x h => (hc i x h).pos.le)
  have hw := hz.weaken (D' := d) (fun i x h => ⟨h,(hc i x h).live⟩)
  apply Tested.iff (hw.mul hv'.conj).1
  intro p x h
  have H := hc p.1 x h
  change |proj (v p.1) ((f p.1).run (pt (v p.1) (r p.1 x)) (τ p.1 x)) - _| < _ ↔ _
  rw [H.hit,(coordinates H.unit _).1]

end Clock

namespace Input
variable {D : ℕ → Prop} {d : Region ℕ} {f : ℕ → Evolution ℂ}
    {F : ℕ → ℂ → ℂ} {v : ℕ → ℂ} {a : ℕ → ℝ} {P : ℕ → ℝ → ℝ}

open Classical in
def time (h : Slit.Input D f F v a P) (i : ℕ) : ℝ → ℝ :=
  if hi : D i then (h.rays i hi).time else fun _ => 0

theorem time_eq (h : Slit.Input D f F v a P) {i : ℕ} (hi : D i) :
    h.time i = (h.rays i hi).time := dite_eq_left hi

/-- Uniform composition with an arbitrary known real input radius.
Validity of the radius is a promise on the input domain. -/
theorem evaluate (h : Slit.Input D f F v a P) {r : ℕ → Pt → ℝ} (hr : Known d r)
    (hd : ∀ i x, d i x → D i ∧ r i x ∈ Ioo 0 (a i)) :
    Known d (fun i x => h.time i (r i x)) ∧ Known d (fun i x => P i (r i x)) := by
  refine Clock.evaluate h.field h.direction hr (fun i x h => (hd i x h).1) ?_
  intro i x hx
  obtain ⟨hi,hm⟩ := hd i x hx
  rw [h.time_eq hi]
  exact (h.rays i hi).hits _ hm

/-- The coordinate is a real number, with no rationality restriction
and no prescribed separation from either endpoint. -/
theorem known (h : Slit.Input D f F v a P) :
    let d := fun i (x : Pt) => D i ∧ x 0 ∈ Ioo 0 (a i)
    Known d (fun i x => h.time i (x 0)) ∧ Known d (fun i x => P i (x 0)) :=
  h.evaluate (Known.coord 0) (fun _ _ h => h)

end Input
end Plane.Slit
