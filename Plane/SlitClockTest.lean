import Plane.SlitClock

/-!
# Testing time certificates uniformly in radius

The first mesh coordinate ranges over time. The second ranges over
a rational interval of radii. A single compact test therefore gives
a time enclosure for every radius in that interval.
-/

noncomputable section
namespace Plane.Slit.Clock
open Set Euler Euler.Net Scalar Numeric Probe
open scoped ComplexConjugate

abbrev Code := (QCode × QCode) × Triple
def lo (q : Code) := val q.1.1
def hi (q : Code) := val q.1.2
def radius (q : Code) (x : Pt) := lo q + (hi q - lo q)*((x 1+1)/2)
def ordered (q : Code) := lo q < hi q ∧ Guard q.2

def sample (f : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (q : Code) (x : Pt) :=
  let z := pt v (radius q x)
  let l := early q.2
  let m := left q.2
  let u := right q.2
  let t := Angular.sample 0 l x
  let s := Angular.sample l m x
  let a := Angular.sample m u x
  ordered q ∧ (f.live z t ∧ 0 < Cycle.speed F v (f.run z t)) ∧
    (f.live z s ∧ (side v (f.run z s) ≠ 0 ∨ proj v (f.run z s) < 0)) ∧
    (f.live z a ∧ 0 < proj v (f.run z a)) ∧
    (f.live z m ∧ side v (f.run z m) < 0) ∧
    (f.live z u ∧ 0 < side v (f.run z u))

theorem rmem {q : Code} (h : lo q < hi q) {x : Pt} (hx : ‖x‖ ≤ 1) :
    radius q x ∈ Icc (lo q) (hi q) := by
  have h' : ‖(![x 1,x 0] : Pt)‖ ≤ 1 := by
    rw [norm_point,max_le_iff] at hx ⊢
    exact ⟨hx.2,hx.1⟩
  exact Angular.interval_sample h h'

theorem onto {q : Code} (h : lo q < hi q) {r a b t : ℝ} (hr : r ∈ Icc (lo q) (hi q))
    (hab : a < b) (ht : t ∈ Icc a b) :
    ∃ x : Pt, ‖x‖ ≤ 1 ∧ radius q x = r ∧ Angular.sample a b x = t := by
  obtain ⟨y,hy,hy'⟩ := Angular.sample_onto h hr
  obtain ⟨z,hz,hz'⟩ := Angular.sample_onto hab ht
  rw [norm_point,max_le_iff] at hy hz
  exact ⟨![z 0,y 0],by rw [norm_point,max_le_iff];exact ⟨hz.1,hy.1⟩,hy',hz'⟩

theorem all_iff (f : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (q : Code) :
    (∀ x, ‖x‖ ≤ 1 → sample f F v q x) ↔
      ordered q ∧ ∀ r ∈ Icc (lo q) (hi q), Valid f F v r q.2 := by
  constructor
  · intro h
    obtain ⟨hlo,hl,hm,hu⟩ := (h 0 (by simp)).1
    refine ⟨⟨hlo,hl,hm,hu⟩,?_⟩
    intro r hr
    obtain ⟨x,hx,rfl,_⟩ := onto hlo hr hl (left_mem_Icc.mpr hl.le)
    refine ⟨hl,hm,⟨hu,hl.trans hm,(h x hx).2.2.2.2.1.2,(h x hx).2.2.2.2.2.2,?_⟩,?_,?_⟩
    · intro t ht
      obtain ⟨y,hy,he,rfl⟩ := onto hlo hr hu ht
      rw [← he]
      exact ⟨(h y hy).2.2.2.1.1,(h y hy).2.2.2.1.2,trivial⟩
    · intro t ht
      obtain ⟨y,hy,he,rfl⟩ := onto hlo hr hl ht
      rw [← he]
      exact (h y hy).2.1
    intro t ht
    obtain ⟨y,hy,he,rfl⟩ := onto hlo hr hm ht
    rw [← he]
    exact (h y hy).2.2.1
  rintro ⟨ho,h⟩ x hx
  obtain ⟨hl,hm,⟨hu,_,h₁,h₂,ha⟩,hd,hb⟩ := h _ (rmem ho.1 hx)
  have hv := ha _ (Angular.interval_sample hu hx)
  exact ⟨ho,hd _ (Angular.interval_sample hl hx),hb _ (Angular.interval_sample hm hx),
    ⟨hv.1,hv.2.1⟩,⟨(ha _ (left_mem_Icc.mpr hu.le)).1,h₁⟩,
    ⟨(ha _ (right_mem_Icc.mpr hu.le)).1,h₂⟩⟩

theorem ordered_pr : PrimrecPred ordered := by
  have h := ltQ_pr.comp (Primrec.fst.comp (Primrec.fst (α := QCode × QCode) (β := Triple)))
    (Primrec.snd.comp .fst)
  exact (h.and (guard_pr.comp .snd)).of_eq fun q => by simp [ordered,ltQ_iff,lo,hi]

variable {α : Type} [Primcodable α] {d : α → Prop}
    {f : α → Evolution ℂ} {F : α → ℂ → ℂ} {v : α → ℂ}

theorem test (s : System (UnitDomain d) f F)
    (hv : K (UnitDomain d) (fun i _ => v i)) {q : α → Code} (hq : Primrec q) :
    Tested (UnitDomain d) (fun i x => sample (f i) (F i) (v i) (q i) x) := by
  have hg : Tested (UnitDomain d) (fun i _ => ordered (q i)) :=
    Tested.const (ordered_pr.comp hq).computablePred.to_re
  refine hg.guard ?_
  let D := fun i x => UnitDomain d i x ∧ ordered (q i)
  have s' := s.weaken (D' := D) (fun _ _ h => h.1)
  have hv' := hv.weaken (D' := D) (fun _ _ h => h.1)
  have hlo : Known D (fun i _ => lo (q i)) :=
    Known.const (Primrec.fst.comp (Primrec.fst.comp hq))
  have hhi : Known D (fun i _ => hi (q i)) :=
    Known.const (Primrec.snd.comp (Primrec.fst.comp hq))
  have hz := (hlo.add ((hhi.sub hlo).mul (Window.unit_known 1))).complex.mul hv'
  have ht := Primrec.snd.comp hq
  have h₀ : Known D (fun i _ => early (q i).2) := Known.const (Primrec.fst.comp ht)
  have h₁ : Known D (fun i _ => left (q i).2) :=
    Known.const (Primrec.fst.comp (Primrec.snd.comp ht))
  have h₂ : Known D (fun i _ => right (q i).2) :=
    Known.const (Primrec.snd.comp (Primrec.snd.comp ht))
  have hp i x (h : D i x) := h.2.2.1
  have hm i x (h : D i x) := h.2.2.2.1
  have hu i x (h : D i x) := h.2.2.2.2
  obtain ⟨h₃,h₃'⟩ := s'.run hz (known_sample Known.zero h₀)
    (fun i x h => (Angular.interval_sample (hp i x h) h.1.2).1)
  obtain ⟨h₄,h₄'⟩ := s'.run hz (known_sample h₀ h₁)
    (fun i x h => (hp i x h).le.trans (Angular.interval_sample (hm i x h) h.1.2).1)
  obtain ⟨h₅,h₅'⟩ := s'.run hz (known_sample h₁ h₂) (fun i x h =>
    ((hp i x h).trans (hm i x h)).le.trans (Angular.interval_sample (hu i x h) h.1.2).1)
  obtain ⟨h₆,h₆'⟩ := s'.run hz h₁ (fun i x h => ((hp i x h).trans (hm i x h)).le)
  obtain ⟨h₇,h₇'⟩ := s'.run hz h₂
    (fun i x h => (((hp i x h).trans (hm i x h)).trans (hu i x h)).le)
  have hf := (s'.weaken (fun _ _ h => h.1)).value h₃'
  have hn := h₄'.mul (hv'.conj.weaken fun _ _ h => h.1)
  exact (h₃.guard (hf.mul (hv'.conj.weaken fun _ _ h => h.1)).2.pos).and
    ((h₄.guard ((hn.2.ne Known.zero).or (hn.1.lt Known.zero))).and
    ((h₅.guard (h₅'.mul (hv'.conj.weaken fun _ _ h => h.1)).1.pos).and
    ((h₆.guard ((h₆'.mul (hv'.conj.weaken fun _ _ h => h.1)).2.lt Known.zero)).and
      (h₇.guard (h₇'.mul (hv'.conj.weaken fun _ _ h => h.1)).2.pos))))

theorem enumerate (s : System (UnitDomain d) f F)
    (hv : K (UnitDomain d) (fun i _ => v i)) :
    ∃ A : α × Code → Prop, REPred A ∧ ∀ i, d i → ∀ q, A (i,q) ↔
      ordered q ∧ ∀ r ∈ Icc (lo q) (hi q), Valid (f i) (F i) (v i) r q.2 := by
  have h := Primrec.fst (α := α) (β := Code)
  obtain ⟨A,hA,h⟩ := (test (d := fun p : α × Code => d p.1)
    (s.precomp h) (hv.precomp h) .snd).compact
  exact ⟨A,hA,fun i hi q => (h (i,q) hi).trans (all_iff ..)⟩

end Plane.Slit.Clock
