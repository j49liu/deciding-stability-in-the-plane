import Plane.SeriesOracleName

/-!
# Uniform upper bounds from coefficient and tail programs

We enumerate a cutoff and a finite list of rational coefficient
approximations. The same certificate format supplies field values
and integer bounds on speed and Lipschitz constants.
-/

noncomputable section
namespace Plane.Euler.Net.Series
open Scalar Rates
variable (p : Program)

def query (V : Args → ℕ) (e R d i j : ℕ) :=
  ∃ b : ℕ × List ℕ, Cert p e R d b.1 b.2 ∧ V (i,b) = j

variable {α : Type} [Primcodable α]

theorem cert_re {e R d n : α → ℕ} {c : α → List ℕ} (he : Primrec e)
    (hr : Primrec R) (hd : Primrec d) (hn : Primrec n) (hc : Primrec c) :
    REPred (fun x => Cert p (e x) (R x) (d x) (n x) (c x)) := by
  unfold Cert
  refine both (pre p.cutoff_re (he.pair (hr.pair (hd.pair hn)))) (enum_all hn ?_)
  have ht := precision_pr (hr.comp Primrec.fst) (hd.comp Primrec.fst)
    (hn.comp Primrec.fst) Primrec.snd
  have hu := (Primrec.list_getD 0).comp (hc.comp Primrec.fst) (Primrec.snd (β := ℕ))
  exact pre p.coeff_re ((he.comp .fst).pair (Primrec.snd.pair (ht.pair hu)))

theorem query_re {V : Args → ℕ} (hv : Primrec V) {e R d i j : α → ℕ} (he : Primrec e)
    (hr : Primrec R) (hd : Primrec d) (hi : Primrec i) (hj : Primrec j) :
    REPred (fun x => query p V (e x) (R x) (d x) (i x) (j x)) := by
  unfold query
  apply enum_exists
  refine both (cert_re p (he.comp .fst) (hr.comp .fst) (hd.comp .fst)
    (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)) ?_
  exact (Primrec.eq.comp (hv.comp ((hi.comp .fst).pair .snd)) (hj.comp .fst)).computablePred.to_re

def oracle {V : Args → ℕ} (hv : Primrec V) : Oracle where
  bound e R M := query p cap e (2*(R+1)) 1 (2*(R+1)) M
  value e d i j := query p V e (radius i) (2*d) i j
  bound_re := by
    have hr : Primrec (fun z : ℕ × ℕ × ℕ => 2*(z.2.1+1)) :=
      Primrec.nat_mul.comp (.const _) (Primrec.succ.comp (Primrec.fst.comp .snd))
    exact query_re p cap_pr .fst hr (.const _) hr (Primrec.snd.comp .snd)
  value_re := by
    have hi : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp .snd)
    exact query_re p hv .fst (radius_pr.comp hi)
      (Primrec.nat_mul.comp (.const _) (Primrec.fst.comp .snd)) hi
      (Primrec.snd.comp (Primrec.snd.comp .snd))

variable {p} {e : ℕ} {a : ℕ → Pt} {F : Pt → Pt}

theorem Names.accurate_oracle (h : Names p e a F) {V : Args → ℕ} (hv : Primrec V)
    (he : ∀ t, pt (V t) = partialValue t) : Accurate (oracle p hv) e F := by
  constructor
  · intro R
    obtain ⟨N,c,hc⟩ := h.cert (2*(R+1)) 1 one_pos
    exact ⟨_,(N,c),hc,rfl⟩
  · rintro R _ ⟨⟨N,c⟩,hc,rfl⟩
    exact bounds h.represents (h.cap hc)
  · intro d hd i
    obtain ⟨N,c,hc⟩ := h.cert (radius i) (2*d) (by positivity)
    exact ⟨_,(N,c),hc,rfl⟩
  · rintro d hd i _ ⟨⟨N,c⟩,hc,rfl⟩
    rw [he]
    have hi : ‖pt i‖ ≤ radius i := (le_add_of_nonneg_right zero_le_one).trans (size_bound i)
    exact (h.approx hc (by positivity) hi).trans_eq (by push_cast; field_simp; ring)

theorem Names.locallyLipschitz (h : Names p e a F) : LocallyLipschitz F := by
  apply local_lipschitz
  intro R
  obtain ⟨N,c,hc⟩ := h.cert (2*(R+1)) 1 one_pos
  exact ⟨_,bounds h.represents (h.cap hc)⟩

theorem named_oracle (p : Program) :
    ∃ o : Oracle, ∀ e a F, Names p e a F → Accurate o e F := by
  obtain ⟨V,hv,he⟩ := prefix_eval
  exact ⟨oracle p hv,fun _ _ _ h => h.accurate_oracle hv he⟩

theorem upper {D : ℕ → Prop} {X : ℕ → Pt → Pt}
    (h : ∀ i, D i → ∃ a, Names p i a (X i)) (hz : ∀ i, D i → X i 0 = 0) :
    Upper PiThree D (fun i => ODE.LS (X i)) ∧ Upper SigmaThree D (fun i => ODE.LAS (X i)) ∧
      Upper PiTwo D (fun i => ODE.GAS (X i)) := by
  obtain ⟨o,ho⟩ := named_oracle p
  refine planar_upper (o := o) ?_ hz ?_
  · intro i hi
    obtain ⟨a,ha⟩ := h i hi
    exact ha.locallyLipschitz
  · intro i hi
    obtain ⟨a,ha⟩ := h i hi
    exact ho _ _ _ ha

end Plane.Euler.Net.Series
