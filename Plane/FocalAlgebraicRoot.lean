import Plane.FocalAlgebraicPoly

/-! # Names for real algebraic numbers

A name specifies a rational polynomial, a rational open interval in the
positive half-line, and a natural shift. The derivative lower bound is
checked on the closed interval. It guarantees uniqueness of the root.
-/
noncomputable section
namespace Plane.Focal.Alg
open _root_.Scalar.Numeric Polynomial Set Filter Topology

abbrev Label := Poly × QCode × QCode × ℕ

def left (a : Label) := val a.2.1
def right (a : Label) := val a.2.2.1
def shift (a : Label) := (a.2.2.2:ℝ)

def Good (a : Label) := 0 < left a ∧ left a < right a ∧
  0 < low (der a.1) (left a) (right a) ∧ atR a.1 (left a) < 0 ∧ 0 < atR a.1 (right a)

lemma increasing {p : Poly} {l r : ℝ} (hl : 0 < l) (hd : 0 < low (der p) l r) :
    StrictMonoOn (atR p) (Icc l r) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) (cont p).continuousOn (fun x hx => ?_)
  rw [(atR_deriv p x).deriv]
  exact hd.trans_le (enclosure _ hl (interior_subset hx)).1

variable {a : Label}

lemma Good.exists_root (ha : Good a) : ∃ x ∈ Ioo (left a) (right a), atR a.1 x = 0 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc ha.2.1.le (cont a.1).continuousOn
    (show (0:ℝ) ∈ _ from ⟨ha.2.2.2.1.le,ha.2.2.2.2.le⟩)
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    exact ha.2.2.2.1.ne he
  · rintro rfl
    exact ha.2.2.2.2.ne' he

open Classical in
def root (a : Label) : ℝ := if h : Good a then h.exists_root.choose else 0

def real (a : Label) := root a - shift a

theorem Good.spec (h : Good a) :
    root a ∈ Ioo (left a) (right a) ∧ atR a.1 (root a) = 0 := by
  rw [root,dite_eq_left h]
  exact h.exists_root.choose_spec

theorem Good.unique (h : Good a) {x : ℝ} (hx : x ∈ Ioo (left a) (right a))
    (he : atR a.1 x = 0) : x = root a :=
  (increasing h.1 h.2.2.1).injOn (Ioo_subset_Icc_self hx)
    (Ioo_subset_Icc_self h.spec.1) (he.trans h.spec.2.symm)

theorem Good.integral (h : Good a) : IsIntegral ℚ (root a) := by
  apply IsAlgebraic.isIntegral
  refine ⟨poly a.1,?_,h.spec.2⟩
  intro he
  have hh := h.2.2.2.1
  simp [atR,he] at hh

theorem Good.negative (h : Good a) : real a < 0 ↔
    (¬shift a < right a) ∨ left a < shift a ∧ shift a < right a ∧
      0 < atR a.1 (shift a) := by
  rw [real,sub_neg]
  obtain ⟨⟨hl,hr⟩,he⟩ := h.spec
  have hm := increasing h.1 h.2.2.1
  constructor
  · intro ht
    by_cases hk : shift a < right a
    · exact .inr ⟨hl.trans ht,hk,he ▸ hm ⟨hl.le,hr.le⟩ ⟨(hl.trans ht).le,hk.le⟩ ht⟩
    · exact .inl hk
  · rintro (hk|⟨hk,hb,hv⟩)
    · exact hr.trans_le (le_of_not_gt hk)
    · exact (hm.lt_iff_lt ⟨hl.le,hr.le⟩ ⟨hk.le,hb.le⟩).mp (by rwa [he])

theorem Good.positive (h : Good a) : 0 < real a ↔
    (¬left a < shift a) ∨ left a < shift a ∧ shift a < right a ∧
      atR a.1 (shift a) < 0 := by
  rw [real,sub_pos]
  obtain ⟨⟨hl,hr⟩,he⟩ := h.spec
  have hm := increasing h.1 h.2.2.1
  constructor
  · intro ht
    by_cases hk : left a < shift a
    · exact .inr ⟨hk,ht.trans hr,he ▸ hm ⟨hk.le,(ht.trans hr).le⟩ ⟨hl.le,hr.le⟩ ht⟩
    · exact .inl hk
  · rintro (hk|⟨hk,hb,hv⟩)
    · exact (le_of_not_gt hk).trans_lt hl
    · exact (hm.lt_iff_lt ⟨hk.le,hb.le⟩ ⟨hl.le,hr.le⟩).mp (by rwa [he])

def Minimal (p : Poly) (x : ℝ) :=
  atR p x = 0 ∧ 0 < atR (der p) x ∧ ∀ f : ℚ[X], aeval x f = 0 → poly p ∣ f

theorem minimal_exists {x : ℝ} (hx : IsIntegral ℚ x) : ∃ p, Minimal p x := by
  have he := minpoly.aeval ℚ x
  have hd := (minpoly.irreducible hx).separable.aeval_derivative_ne_zero he
  rcases hd.lt_or_gt with ht|ht
  · obtain ⟨p,hp⟩ := poly_surj (-minpoly ℚ x)
    refine ⟨p,by simp [Minimal,atR,poly_der,hp,he,ht]; exact fun f hf => minpoly.dvd ℚ x hf⟩
  · obtain ⟨p,hp⟩ := poly_surj (minpoly ℚ x)
    exact ⟨p,by simp [Minimal,atR,poly_der,hp,he,ht]; exact fun f hf => minpoly.dvd ℚ x hf⟩

theorem Minimal.bracket {p : Poly} {x : ℝ} (h : Minimal p x)
    (hx : 0 < x) (m : ℕ) {W : ℝ × ℝ → Prop}
    (hw : ∀ᶠ z in 𝓝 (x,x), W z) :
    ∃ l r : QCode, Good (p,l,r,m) ∧ x ∈ Ioo (val l) (val r) ∧ W (val l,val r) := by
  have h₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,x), 0 < z.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hx)
  have h₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,x), 0 < low (der p) z.1 z.2 :=
    (low_cont _).continuousAt.eventually (lt_mem_nhds (by simpa using h.2.1))
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (h₁.and (h₂.and hw))
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (sub_lt_self x hε)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
  have hnear : dist ((l:ℝ),(r:ℝ)) (x,x) < ε := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
    constructor <;> constructor <;> linarith
  obtain ⟨hpos,hd,hw⟩ := hh hnear
  refine ⟨codeQ l,codeQ r,?_⟩
  simp only [Good,left,right,val_codeQ]
  have hm := increasing hpos hd
  refine ⟨⟨hpos,hl'.trans hr,hd,?_,?_⟩,⟨hl',hr⟩,hw⟩
  · exact (hm ⟨le_rfl,(hl'.trans hr).le⟩ ⟨hl'.le,hr.le⟩ hl').trans_eq h.1
  · exact h.1.symm.trans_lt (hm ⟨hl'.le,hr.le⟩ ⟨(hl'.trans hr).le,le_rfl⟩ hr)

theorem represent {x : ℝ} (hx : IsIntegral ℚ x) : ∃ a, Good a ∧ real a = x := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-x)
  obtain ⟨p,hp⟩ := minimal_exists (hx.add (isIntegral_natCast m))
  obtain ⟨l,r,ha,hh,_⟩ := hp.bracket (by linarith) m (W := fun _ => True)
    (Eventually.of_forall fun _ => trivial)
  exact ⟨_,ha,by rw [real,← ha.unique hh hp.1];exact add_sub_cancel_right x _⟩

end Plane.Focal.Alg
