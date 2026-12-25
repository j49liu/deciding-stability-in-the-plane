import Plane.RayPartition

/-!
# Polynomial fields and the eventual answer on a vertical ray

Only the degree of the horizontal component enters the bound. The other
component need not be polynomial if the regularity and sign hypotheses
are given separately.
-/

namespace Plane.Ray
open Set Filter

variable {d : ℕ}

theorem Pieces.tail {P : ℝ → Prop} (h : Pieces P d) :
    (∀ᶠ y in atTop, P y) ∨ (∀ᶠ y in atTop, ¬ P y) := by
  obtain ⟨J,hcov,hconn,_,hmono⟩ := h
  have hex : ∃ i, ∃ᶠ y in atTop, y ∈ J i := by
    by_contra h
    have he : ∀ᶠ y in atTop, ∀ i, y ∉ J i :=
      eventually_all.mpr fun i => not_frequently.mp (fun hi => h ⟨i,hi⟩)
    obtain ⟨y,hy,hpos⟩ := (he.and (eventually_gt_atTop (0:ℝ))).exists
    have hu : y ∈ ⋃ i, J i := hcov.symm ▸ (show y ∈ Ioi 0 from hpos)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact hy i hi
  obtain ⟨i,hi⟩ := hex
  obtain ⟨a,ha⟩ := hi.exists
  have ht : ∀ᶠ y in atTop, y ∈ J i := by
    filter_upwards [eventually_ge_atTop a] with y hy
    obtain ⟨b,hb,hb'⟩ := (hi.and_eventually (eventually_ge_atTop y)).exists
    exact (hconn i).out ha hb ⟨hy,hb'⟩
  rcases hmono i with hm | hm
  · by_cases hp : ∃ x ∈ J i, P x
    · obtain ⟨x,hx,hp⟩ := hp
      exact .inl ((ht.and (eventually_ge_atTop x)).mono fun y hy => hm hx hy.1 hy.2 hp)
    · exact .inr (ht.mono fun y hy hy' => hp ⟨y,hy,hy'⟩)
  · by_cases hp : ∃ x ∈ J i, ¬ P x
    · obtain ⟨x,hx,hp⟩ := hp
      exact .inr ((ht.and (eventually_ge_atTop x)).mono fun y hy =>
        fun hy' => hp (hm hx hy.1 hy.2 hy'))
    · exact .inl (ht.mono fun y hy => of_not_not fun hy' => hp ⟨y,hy,hy'⟩)

/-- The first part of Proposition 3.5. The basin indicator on every
horizontal ray is antitone, including the case of the empty interval. -/
theorem c1_ray {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F)
    (hv : ∀ z : ℂ, z.re = 0 → (F z).re = 0)
    (hh : ∀ z : ℂ, z.im = 0 → (F z).im = 0)
    (hd : ∀ z : ℂ, 0 ≤ z.re → 0 < z.im → (F z).im < 0)
    (hs : ODE.LAS F) {b : ℝ} (hb : 0 < b) :
    AntitoneOn (fun x => member F x b) (Ioi 0) := by
  have h : Data F := ⟨hF.locallyLipschitz,hv,hh,hd⟩
  exact fun _ hx _ _ hxy => h.initial hs hb hx hxy

noncomputable section
open MvPolynomial

abbrev Poly := MvPolynomial (Fin 2) ℝ

def atPoint (p : Poly) (z : ℂ) := eval ![z.re,z.im] p

def field (p q : Poly) (z : ℂ) : ℂ := ⟨atPoint p z,atPoint q z⟩

theorem slice (p : Poly) (a : ℝ) :
    ∃ s : Polynomial ℝ, s.natDegree ≤ p.totalDegree ∧
      ∀ y : ℝ, atPoint p ⟨a,y⟩ = s.eval y := by
  let v : Fin 1 → ℝ := fun _ => a
  let t : Poly := rename Fin.rev p
  refine ⟨Polynomial.map (eval v) (finSuccEquiv ℝ 1 t),?_,fun y => ?_⟩
  · apply Polynomial.natDegree_map_le.trans
    rw [natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ _).trans (totalDegree_rename_le _ _)
  · rw [← eval_eq_eval_mv_eval',show t = rename Fin.rev p from rfl,eval_rename]
    have he : (Fin.cons y v : Fin 2 → ℝ) ∘ Fin.rev = ![a,y] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    rfl

theorem atPoint_c1 (p : Poly) : ContDiff ℝ 1 (atPoint p) := by
  unfold atPoint
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const (c := a) : ContDiff ℝ 1 (fun _ : ℂ => a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have hc : ContDiff ℝ 1 (fun z : ℂ => ![z.re,z.im] i) := by
      fin_cases i
      · exact Complex.reCLM.contDiff
      · exact Complex.imCLM.contDiff
    simpa using hp.mul hc

theorem field_c1 (p q : Poly) : ContDiff ℝ 1 (field p q) := by
  have he : field p q = fun z => (atPoint p z : ℂ) + atPoint q z * Complex.I := by
    funext z
    apply Complex.ext <;> simp [field]
  rw [he]
  exact (Complex.ofRealCLM.contDiff.comp (atPoint_c1 p)).add
    ((Complex.ofRealCLM.contDiff.comp (atPoint_c1 q)).mul contDiff_const)

theorem Data.polynomial {F : ℂ → ℂ} (h : Data F) (hs : ODE.LAS F) {a : ℝ} (ha : 0 < a)
    (p : Poly) (hp : p.totalDegree ≤ d) (he : ∀ z, (F z).re = atPoint p z) :
    Pieces (member F a) d := by
  obtain ⟨s,hdeg,hval⟩ := slice p a
  exact h.degree_bound hs ha s (hdeg.trans hp) (fun y => (he _).trans (hval y))

/-- Proposition 3.5 for a polynomial vector field. Axis invariance
is expressed by tangency, and the sink assumption by local asymptotic
stability. The conclusion concerns actual forward integral curves. -/
theorem polynomial_ray (p q : Poly) (hp : p.totalDegree ≤ d)
    (hv : ∀ z : ℂ, z.re = 0 → atPoint p z = 0)
    (hh : ∀ z : ℂ, z.im = 0 → atPoint q z = 0)
    (hd : ∀ z : ℂ, 0 ≤ z.re → 0 < z.im → atPoint q z < 0)
    (hs : ODE.LAS (field p q)) :
    (∀ b x y : ℝ, 0 < b → 0 < x → x ≤ y →
      member (field p q) y b → member (field p q) x b) ∧
    ∀ a : ℝ, 0 < a → Pieces (member (field p q) a) d ∧
      ((∀ᶠ b in atTop, member (field p q) a b) ∨
        (∀ᶠ b in atTop, ¬ member (field p q) a b)) := by
  have h : Data (field p q) := ⟨(field_c1 _ _).locallyLipschitz,hv,hh,hd⟩
  refine ⟨fun _ _ _ => h.initial hs,fun a ha => ?_⟩
  have hm := h.polynomial hs ha p hp (fun _ => rfl)
  exact ⟨hm,hm.tail⟩

end
end Plane.Ray
