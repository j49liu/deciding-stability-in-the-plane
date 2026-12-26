import Plane.BlowupJetEigen

/-! # Two-sided tests on a graph of exact Taylor coefficients -/
noncomputable section
namespace Plane.BlowupJet.Eigen
open AlgebraicSeries Euler Euler.Net Focal.Exact
open Isolates (Graph Coeff)

variable {g : Graph} {e : ℕ} {A : JetData} {F : LocalMap}

def Answers (g : Graph) (P : LocalMap → Prop) :=
  ∃ Y N : ℕ → Prop, REPred Y ∧ REPred N ∧
    ∀ {e A F}, Coefficients g e A → HasFPowerSeriesAt F (series A) 0 →
      (Y e ↔ P F) ∧ (N e ↔ ¬ P F)

def read (g : Graph) (P : ℝ → ℝ → Prop) (e : ℕ) :=
  ∃ v w, g e 1 0 v ∧ g e 0 1 w ∧ P (tr (vector v) (vector w)) (det (vector v) (vector w))

variable {P : ℝ → ℝ → Prop}

theorem read_iff (h : Coefficients g e A) :
    read g P e ↔ P (tr (A (1,0)) (A (0,1))) (det (A (1,0)) (A (0,1))) := by
  constructor
  · rintro ⟨v,w,hv,hw,hp⟩
    rwa [← h.exactCoeff _ _ _ hv,← h.exactCoeff _ _ _ hw]
  · intro hp
    obtain ⟨v,hv⟩ := h.get 1 0
    obtain ⟨w,hw⟩ := h.get 0 1
    refine ⟨v,w,hv,hw,?_⟩
    rwa [h.exactCoeff _ _ _ hv,h.exactCoeff _ _ _ hw]

theorem read_re (hg : Isolates.Enumerable g) (hp : Test P) : REPred (read g P) := by
  unfold read Isolates.Enumerable at *
  apply enum_exists
  apply enum_exists
  have hx := Primrec.fst (α := ℕ × Coeff) (β := Coeff)
  have he := Primrec.fst.comp hx
  have hv := Primrec.snd.comp hx
  have hw := Primrec.snd (α := ℕ × Coeff) (β := Coeff)
  have ha := Known.code algebraicNames (Primrec.fst.comp hv)
  have hb := Known.code algebraicNames (Primrec.fst.comp hw)
  have hc := Known.code algebraicNames (Primrec.snd.comp hv)
  have hd := Known.code algebraicNames (Primrec.snd.comp hw)
  apply both (Euler.pre hg (he.pair ((Primrec.const 1).pair ((Primrec.const 0).pair hv))))
  apply both (Euler.pre hg (he.pair ((Primrec.const 0).pair ((Primrec.const 1).pair hw))))
  exact (hp _ (ha.add hd) ((ha.mul hd).sub (hb.mul hc))).1

theorem at_iff (hf : HasFPowerSeriesAt F (series A) 0) :
    At P F ↔ Has P (tr (A (1,0)) (A (0,1))) (det (A (1,0)) (A (0,1))) := by
  simp only [At,Has,spectrum_iff hf]

theorem spectral (hg : Isolates.Enumerable g) (hp : Test P) : Answers g (At P) := by
  have hh := has_test hp
  refine ⟨read g (Has P),read g (fun t d => ¬ Has P t d),read_re hg hh,read_re hg hh.not,?_⟩
  intro e A F he hf
  rw [read_iff he,read_iff he,at_iff hf]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem reduced (hg : Isolates.Enumerable g) : Answers g Reduced := by
  obtain ⟨Y,N,hy,hn,h⟩ := spectral hg Test.allowed
  refine ⟨Y,N,hy,hn,?_⟩
  intro e A F he hf
  rw [reduced_iff hf]
  exact h he hf

theorem Answers.and {P Q : LocalMap → Prop} (hp : Answers g P) (hq : Answers g Q) :
    Answers g (fun F => P F ∧ Q F) := by
  obtain ⟨Y,N,hy,hn,h⟩ := hp
  obtain ⟨U,V,hu,hv,k⟩ := hq
  refine ⟨_,_,both hy hu,either hn hv,?_⟩
  intro e A F he hf
  rw [(h he hf).1,(h he hf).2,(k he hf).1,(k he hf).2]
  tauto

theorem Answers.or {P Q : LocalMap → Prop} (hp : Answers g P) (hq : Answers g Q) :
    Answers g (fun F => P F ∨ Q F) := by
  obtain ⟨Y,N,hy,hn,h⟩ := hp
  obtain ⟨U,V,hu,hv,k⟩ := hq
  refine ⟨_,_,either hy hu,both hn hv,?_⟩
  intro e A F he hf
  rw [(h he hf).1,(h he hf).2,(k he hf).1,(k he hf).2]
  tauto

theorem Answers.not {P : LocalMap → Prop} (hp : Answers g P) :
    Answers g (fun F => ¬ P F) := by
  obtain ⟨Y,N,hy,hn,h⟩ := hp
  refine ⟨N,Y,hn,hy,?_⟩
  intro e A F he hf
  exact ⟨(h he hf).2,(h he hf).1.trans not_not.symm⟩

theorem vanishes (hg : Isolates.Enumerable g) : Answers g (fun F => F 0 = 0) := by
  refine ⟨_,_,query_re hg zero_re .id (.const 0) (.const 0),
    query_re hg nonzero_re .id (.const 0) (.const 0),?_⟩
  intro e A F he hf
  simp only [id_eq,origin hf]
  exact ⟨query_zero he _ _,query_nonzero he _ _⟩

theorem transverse (hg : Isolates.Enumerable g) (i : Fin 2) :
    Answers g (fun F => F 0 i ≠ 0) := by
  have hv : Value (fun y : Coeff => vector y i) := by
    fin_cases i
    · exact Known.code _ .fst
    · exact Known.code _ .snd
  refine ⟨_,_,query_re hg (ne_re hv (Known.zero _)) .id (.const 0) (.const 0),
    query_re hg (hv.eq_re (Known.zero _)) .id (.const 0) (.const 0),?_⟩
  intro e A F he hf
  simp only [id_eq,origin hf,not_ne_iff]
  obtain ⟨y,hy⟩ := he.get 0 0
  constructor
  · constructor
    · rintro ⟨z,hz,hz'⟩
      rwa [← he.exactCoeff _ _ _ hz]
    · exact fun hh => ⟨y,hy,by simpa only [he.exactCoeff _ _ _ hy] using hh⟩
  · constructor
    · rintro ⟨z,hz,hz'⟩
      rwa [← he.exactCoeff _ _ _ hz]
    · exact fun hh => ⟨y,hy,by simpa only [he.exactCoeff _ _ _ hy] using hh⟩

end Plane.BlowupJet.Eigen
