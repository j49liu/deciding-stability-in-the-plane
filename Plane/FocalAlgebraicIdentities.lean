import Plane.FocalAlgebraicPrimitive

/-!
# Arithmetic certificates via one univariate minimal polynomial

The equalities in a certificate are tested only at natural numbers
through an explicit degree bound. A witness polynomial for each
divisibility supplies a certificate of vanishing at the generator.
-/
noncomputable section
namespace Plane.Focal.Alg
open _root_.Scalar.Numeric Polynomial Set Filter Topology

def ZeroAt (q w : Poly) (d : ℕ) (g : ℝ → ℝ) :=
  ∀ i < d + weight q + weight w + 1, g i = atR q i * atR w i

variable {q w : Poly} {d : ℕ} {x : ℝ} {g : ℝ → ℝ}

theorem ZeroAt.sound (hz : ZeroAt q w d g) (f : ℚ[X]) (hd : f.natDegree ≤ d)
    (he : ∀ t, g t = aeval t f) (hx : atR q x = 0) : g x = 0 := by
  let P := (f-poly q * poly w).map (algebraMap ℚ ℝ)
  have hp : P.natDegree ≤ d + weight q + weight w := by
    apply natDegree_map_le.trans
    apply (natDegree_sub_le _ _).trans
    have hfg := (natDegree_mul_le (p := poly q) (q := poly w)).trans
      (Nat.add_le_add (degree q) (degree w))
    omega
  have hv (t : ℝ) : P.eval t = g t - atR q t * atR w t := by
    simp only [P,he,atR,eval_map,← aeval_def,map_sub,map_mul]
  have h0 : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := fun i : Fin (d + weight q + weight w + 1) => (i.val:ℝ))
    (fun i j hij => Fin.ext (Nat.cast_injective hij))
    (fun i => by rw [hv,hz _ i.isLt,sub_self]) (by simpa using Nat.lt_succ_of_le hp)
  simpa only [h0,hx,eval_zero,zero_mul,sub_zero] using (hv x).symm

theorem Minimal.certify (hq : Minimal q x) (d : ℕ) (f : ℚ[X])
    (he : ∀ t, g t = aeval t f) (hz : g x = 0) :
    ∃ w, ZeroAt q w d g := by
  obtain ⟨p,hp⟩ := hq.2.2 f ((he x).symm.trans hz)
  obtain ⟨w,hw⟩ := poly_surj p
  refine ⟨w,fun i _ => ?_⟩
  rw [he,hp,map_mul,atR,atR,hw]

abbrev Projection := Poly × Poly

def Factors (a : Label) (q : Poly) (v : Projection) :=
  ZeroAt q v.2 (weight a.1 * weight v.1) (fun x => atR a.1 (atR v.1 x))

def Inside (a : Label) (u : Poly) (z : ℝ × ℝ) :=
  left a < low u z.1 z.2 ∧ low u z.2 z.1 < right a

def Projects (a t : Label) (v : Projection) :=
  Factors a t.1 v ∧ Inside a v.1 (left t,right t)

variable {a t : Label} {v : Projection}

theorem Projects.value (hv : Projects a t v) (ha : Good a) (ht : Good t) :
    atR v.1 (root t) = root a := by
  apply ha.unique
  · have hs := enclosure v.1 ht.1 (Ioo_subset_Icc_self ht.spec.1)
    exact ⟨hv.2.1.trans_le hs.1,hs.2.trans_lt hv.2.2⟩
  · exact hv.1.sound ((poly a.1).comp (poly v.1))
      (natDegree_comp_le.trans (Nat.mul_le_mul (degree a.1) (degree v.1)))
      (by simp [atR,aeval_comp]) ht.spec.2

theorem Minimal.project (hq : Minimal q x) (ha : Good a) {u : Poly}
    (hu : atR u x = root a) :
    ∃ v, v.1 = u ∧ Factors a q v ∧ ∀ᶠ z in 𝓝 (x,x), Inside a u z := by
  obtain ⟨w,hw⟩ := hq.certify (g := fun z => atR a.1 (atR u z))
    (weight a.1 * weight u) ((poly a.1).comp (poly u))
    (by simp [atR,aeval_comp]) (by rw [hu];exact ha.spec.2)
  have hl : Continuous (fun z : ℝ × ℝ => low u z.2 z.1) :=
    (low_cont u).comp continuous_swap
  refine ⟨(u,w),rfl,hw,?_⟩
  have h₁ : ∀ᶠ z in 𝓝 (x,x), left a < low u z.1 z.2 :=
    (low_cont u).continuousAt.eventually (lt_mem_nhds (by simpa [hu] using ha.spec.1.1))
  have h₂ : ∀ᶠ z in 𝓝 (x,x), low u z.2 z.1 < right a :=
    hl.continuousAt.eventually (gt_mem_nhds (by simpa [hu] using ha.spec.1.2))
  exact h₁.and h₂

def op {R : Type} [Add R] [Mul R] (mul : Bool) (x y : R) :=
  if mul then x*y else x+y

def shifted (a : Label) (u : Poly) := poly u - (a.2.2.2 : ℚ[X])
def image (a : Label) (u : Poly) (x : ℝ) := atR u x - shift a

def relation (mul : Bool) (a b c : Label) (u v w : Poly) (x : ℝ) :=
  op mul (image a u x) (image b v x) - image c w x

def relationPoly (mul : Bool) (a b c : Label) (u v w : Poly) :=
  op mul (shifted a u) (shifted b v) - shifted c w

theorem relation_eval (mul : Bool) (a b c : Label) (u v w : Poly) (x : ℝ) :
    relation mul a b c u v w x = aeval x (relationPoly mul a b c u v w) := by
  cases mul <;> simp [relation,relationPoly,op,shifted,image,atR,shift]

theorem relation_degree (mul : Bool) (a b c : Label) (u v w : Poly) :
    (relationPoly mul a b c u v w).natDegree ≤ weight u + weight v + weight w := by
  have hs (a : Label) (p : Poly) : (shifted a p).natDegree ≤ weight p :=
    (natDegree_sub_le _ _).trans (max_le (degree p) (by simp))
  have ho : (op mul (shifted a u) (shifted b v)).natDegree ≤ weight u + weight v := by
    cases mul
    · exact (natDegree_add_le _ _).trans (max_le
        ((hs a u).trans (Nat.le_add_right ..)) ((hs b v).trans (Nat.le_add_left ..)))
    · exact natDegree_mul_le.trans (Nat.add_le_add (hs _ _) (hs _ _))
  exact (natDegree_sub_le _ _).trans (max_le (ho.trans (Nat.le_add_right ..))
    ((hs c w).trans (Nat.le_add_left ..)))

end Plane.Focal.Alg
