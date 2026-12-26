import Plane.ShearWalk

/-! # Signed correctness at a chart with arbitrary auxiliary data -/

noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet
open Resolve (Jet Expansion)
open Focal.Exact (algebraicNames)
open Eigen (ChildInput)

def Signed (z : Bool) (Y : State → Prop) (A : Jet) (F : Pt → Pt) (b : Bool) :=
  ∀ {e}, Coefficients machine e A → ∀ x y r i j : Bool, (x = true ↔ Inv A false) →
    (b = true → (y = true ↔ Inv A true)) →
    (Y ((b,x,y,e),r,i,j) ↔ answer z (Incoming F (sign r) (region b i j)))

theorem Signed.search (z : Bool) :
    ∃ Y : State → Prop, REPred Y ∧ ∀ {A F}, Expansion A F → Alone F →
      ∀ b, Signed z Y A F b := by
  obtain ⟨Y,hy,h⟩ := signed_re z
  exact ⟨Y,hy,fun ha hf b _ he => h he ha hf b⟩

variable {z b x y s : Bool} {Y : State → Prop} {e k m : ℕ} {A : Jet} {F G : Pt → Pt}

theorem Signed.query_iff {p : ChildInput}
    (h : Signed z Y (child A s (algebraicNames.val p.2.2.2) m) G b)
    (he : Coefficients machine p.2.2.1 A) (ho : Decision.Old s p A)
    (hs : Step A F s (algebraicNames.val p.2.2.2) m G)
    (hb : b = true ↔ Eigen.Corner p) (r u v : Bool) :
    queryChild Y p s u r v ↔
      answer z (Incoming G (sign r * orientation s u m) (region b u v)) := by
  have hm : Leading m (stepRaw (Eigen.step s p) A) := hs.leading
  have hc := next_coeff he hm
  have hk : b = true → (p.2.1 = true ↔ Inv (child A s (algebraicNames.val p.2.2.2) m) true) := by
    intro h0
    obtain ⟨h0,hz⟩ := hb.mp h0
    have hv := hs.leading
    rw [hz] at hv ⊢
    exact (ho h0).trans (retained_inv_iff hv).symm
  have ht (x : Bool) (hx : Eigen.New s p.2.2.1 x) :
      Y ((b,x,p.2.1,Eigen.child s p),turn r s u m,u,v) ↔
      answer z (Incoming G (sign r * orientation s u m) (region b u v)) := by
    rw [← turn_sign]
    exact h hc x p.2.1 _ u v (Decision.new_spec (p := p) hx he hs.leading) hk
  constructor
  · rintro ⟨l,hl',b',x,hb',hx,hy⟩
    obtain rfl : l = m := ((orderAt_iff he _ _).mp hl').unique hm
    obtain rfl : b' = b := Bool.eq_iff_iff.mpr (hb'.trans hb.symm)
    exact (ht x hx).mp hy
  · intro hq
    obtain ⟨l,x,w,hw⟩ := Axis.cover_exists he (leading_nontrivial hs.leading) s
    exact ⟨_,(orderAt_iff he _ _).mpr hm,b,x,hb,⟨l,w,hw⟩,(ht x ⟨l,w,hw⟩).mpr hq⟩

theorem Signed.visit_iff
    (h : Signed z Y (child A s (algebraicNames.val k) m) G (old b s (algebraicNames.val k)))
    (he : Coefficients machine e A)
    (hx : x = true ↔ Inv A false) (hy : b = true → (y = true ↔ Inv A true))
    (hs : Step A F s (algebraicNames.val k) m G)
    (hc : s = true → algebraicNames.val k = 0) (r i j u : Bool) :
    visit Y ((b,x,y,e),r,i,j) s k u ↔ answer z (Incoming G (sign r * orientation s u m)
      (region (old b s (algebraicNames.val k)) u (retained i j s u))) := by
  cases s
  · exact h.query_iff (s := false) (p := (b,y,e,k)) he hy hs (by simp [old,Eigen.Corner])
      r u (retained i j false u)
  · exact h.query_iff (s := true) (p := (true,x,e,k)) he (fun _ => hx) hs
      (by simp [old,Eigen.Corner,hc rfl]) r u (retained i j true u)

theorem Signed.root_iff (h : Signed z Y (child A s (algebraicNames.val k) m) G false)
    (he : Coefficients machine e A) (hs : Step A F s (algebraicNames.val k) m G) (u : Bool) :
    visitRoot Y e s k u ↔ answer z (Incoming G (orientation s u m) (region false u false)) := by
  have hv := h.query_iff (p := (false,false,e,k)) he (by simp [Decision.Old]) hs
    (by simp [Eigen.Corner]) false u false
  simpa only [visitRoot,show sign false = 1 from rfl,one_mul] using hv

end Plane.Foliate
