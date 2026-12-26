import Plane.SlitSearch

/-! # Rational departure, avoidance and arrival times give an enumeration -/
noncomputable section
namespace Plane.Slit
open Set Euler Euler.Net Scalar Numeric Probe Filter Topology

theorem check_iff (f : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (r : ℝ) (q : Triple) (b : Bool) :
    (∀ x, ‖x‖ ≤ 1 → Guard q ∧ Body f F v r q b x) ↔
    Cert f F v r (compareAt b r) (early q) (left q) (right q) := by
  constructor
  · intro h
    obtain ⟨⟨hl,hm,hu⟩,_,_,_,h₁,h₂⟩ := h 0 (by simp)
    refine ⟨hl,hm,⟨hu,hl.trans hm,h₁.2,h₂.2,?_⟩,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := Angular.sample_onto hu ht
      exact (h x hx).2.2.2.1
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := Angular.sample_onto hl ht
      exact (h x hx).2.1
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := Angular.sample_onto hm ht
      exact (h x hx).2.2.1
  rintro ⟨hl,hm,⟨hu,_,h₁,h₂,ha⟩,hd,hb⟩ x hx
  exact ⟨⟨hl,hm,hu⟩,hd _ (Angular.interval_sample hl hx),
    hb _ (Angular.interval_sample hm hx),ha _ (Angular.interval_sample hu hx),
    ⟨(ha _ (left_mem_Icc.mpr hu.le)).1,h₁⟩,⟨(ha _ (right_mem_Icc.mpr hu.le)).1,h₂⟩⟩

theorem detection {f : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {r T y : ℝ}
    (D : Data f F v r T y) (hc : Continuous F) (hd : f.Solves F) (b : Bool) :
    (∃ q, ∀ x, ‖x‖ ≤ 1 → Guard q ∧ Body f F v r q b x) ↔ compareAt b r y := by
  constructor
  · rintro ⟨q,h⟩
    exact sound D hd ((check_iff ..).mp h)
  intro h
  have hg : ∀ᶠ s in 𝓝 y, compareAt b r s := by
    cases b
    · exact gt_mem_nhds (show y < r from h)
    exact lt_mem_nhds (show r < y from h)
  obtain ⟨l,m,u,he⟩ := complete D hc hd hg
  refine ⟨(Window.ofRat l,Window.ofRat m,Window.ofRat u),(check_iff ..).mpr ?_⟩
  simpa only [early,left,right,← Window.coe_toRat,Window.toRat_ofRat] using he

variable {α : Type} [Primcodable α] {d : α → Prop} {f : α → Evolution ℂ}
    {F : α → ℂ → ℂ} {v : α → ℂ} {r : α → ℝ}

theorem check_test (s : System (UnitDomain d) f F)
    (hv : K (UnitDomain d) (fun i _ => v i)) (hr : Known (UnitDomain d) (fun i _ => r i))
    {q : α → Triple} (hq : Primrec q) (b : Bool) :
    Tested (UnitDomain d) (fun i x => Guard (q i) ∧ Body (f i) (F i) (v i) (r i) (q i) b x) := by
  have hg : Tested (UnitDomain d) (fun i _ => Guard (q i)) :=
    Tested.const (guard_pr.comp hq).computablePred.to_re
  refine hg.guard (body_test (s.weaken fun _ _ h => h.1)
    (hv.weaken fun _ _ h => h.1) (hr.weaken fun _ _ h => h.1) hq ?_ b)
  exact fun _ _ h => ⟨h.2,h.1.2⟩

theorem search (s : System (UnitDomain d) f F)
    (hv : K (UnitDomain d) (fun i _ => v i)) (hr : Known (UnitDomain d) (fun i _ => r i))
    (b : Bool) : ∃ A, REPred A ∧ ∀ i, d i → ∀ T y, Data (f i) (F i) (v i) (r i) T y →
      Continuous (F i) → (f i).Solves (F i) → (A i ↔ compareAt b (r i) y) := by
  have h₁ := Primrec.fst (α := α) (β := Triple)
  obtain ⟨A,hA,h⟩ := (check_test (d := fun p : α × Triple => d p.1)
    (s.precomp h₁) (hv.precomp h₁) (hr.precomp h₁) .snd b).compact
  refine ⟨fun i => ∃ q, A (i,q),enum_exists (P := fun i q => A (i,q)) hA,?_⟩
  intro i hi T y hD hc hd
  rw [← detection hD hc hd]
  exact exists_congr fun q => h (i,q) hi

end Plane.Slit
