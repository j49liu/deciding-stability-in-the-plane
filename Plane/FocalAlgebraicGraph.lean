import Plane.FocalAlgebraicIdentities

/-! # Soundness and completeness of algebraic arithmetic witnesses -/
noncomputable section
namespace Plane.Focal.Alg
open _root_.Scalar.Numeric Polynomial Set Filter Topology

abbrev Check := Label × Projection × Projection × Projection × Poly

def Verifies (mul : Bool) (a b c : Label) (s : Check) :=
  Good s.1 ∧ Projects a s.1 s.2.1 ∧ Projects b s.1 s.2.2.1 ∧ Projects c s.1 s.2.2.2.1 ∧
    ZeroAt s.1.1 s.2.2.2.2 (weight s.2.1.1 + weight s.2.2.1.1 + weight s.2.2.2.1.1)
      (relation mul a b c s.2.1.1 s.2.2.1.1 s.2.2.2.1.1)

variable {a b c : Label} {mul : Bool}

theorem verifies_iff (ha : Good a) (hb : Good b) (hc : Good c) :
    (∃ s, Verifies mul a b c s) ↔ op mul (real a) (real b) = real c := by
  constructor
  · rintro ⟨⟨t,u,v,w,z⟩,ht,hu,hv,hw,hz⟩
    have he := hz.sound (relationPoly mul a b c u.1 v.1 w.1)
      (relation_degree ..) (relation_eval mul a b c u.1 v.1 w.1) ht.spec.2
    change relation mul a b c u.1 v.1 w.1 (root t) = 0 at he
    rw [relation,image,image,image,hu.value ha ht,hv.value hb ht,hw.value hc ht] at he
    exact sub_eq_zero.mp he
  · intro he
    obtain ⟨x,hx,hi,⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := primitive ha.integral hb.integral hc.integral
    obtain ⟨q,hq⟩ := minimal_exists hi
    obtain ⟨U,hU,h₁,h₁'⟩ := hq.project ha hu
    obtain ⟨V,hV,h₂,h₂'⟩ := hq.project hb hv
    obtain ⟨W,hW,h₃,h₃'⟩ := hq.project hc hw
    obtain ⟨l,r,ht,_,ha',hb',hc'⟩ := hq.bracket hx 0 (h₁'.and (h₂'.and h₃'))
    have hz : relation mul a b c u v w x = 0 := by
      rw [relation,image,image,image,hu,hv,hw]
      exact sub_eq_zero.mpr he
    obtain ⟨z,hz⟩ := hq.certify (weight u + weight v + weight w)
      (relationPoly mul a b c u v w) (relation_eval mul a b c u v w) hz
    subst u v w
    exact ⟨((q,l,r,0),U,V,W,z),ht,⟨h₁,ha'⟩,⟨h₂,hb'⟩,⟨h₃,hc'⟩,hz⟩

end Plane.Focal.Alg
