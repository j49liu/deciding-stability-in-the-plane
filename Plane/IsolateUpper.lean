import Plane.IsolateEffective

/-!
# Semideciding isolation from exact algebraic Taylor coefficients

The certificates include a radius and exponent for a polynomial lower
bound on the Taylor jet. Their enumeration uses only computable arithmetic
and comparisons of real algebraic numbers.
-/
noncomputable section
namespace Plane.Isolates
open Euler Euler.Net Level Focal.Exact
variable {g : Graph}

private theorem valid_jet_re {α : Type} [Primcodable α] (hg : Enumerable g)
    {e k t : α → ℕ} (he : Primrec e) (hk : Primrec k) (ht : Primrec t) :
    REPred (fun a => Valid g (e a) (k a) (t a)) := by
  unfold Valid
  apply enum_all (Primrec.succ.comp hk)
  apply enum_all (Primrec.succ.comp .snd)
  have hz : Primrec (fun a : (α × ℕ) × ℕ => a.1.1) := Primrec.fst.comp .fst
  have hi : Primrec (fun a : (α × ℕ) × ℕ => a.1.2) := Primrec.snd.comp .fst
  have hq := at_pr.comp ((ht.comp hz).pair (hi.pair .snd))
  unfold Enumerable at hg
  exact Euler.pre hg ((he.comp hz).pair (Primrec.snd.pair
    ((Primrec.nat_sub.comp hi .snd).pair hq)))

def Certified (g : Graph) (e n k : ℕ) := ∃ T, Valid g e k T ∧ Guard k T n

theorem certified_re (hg : Enumerable g) :
    REPred (fun p : ℕ × ℕ × ℕ => Certified g p.1 p.2.1 p.2.2) := by
  unfold Certified
  apply enum_exists
  have hq := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ))
  exact both (valid_jet_re hg (Primrec.fst.comp .fst) (Primrec.snd.comp hq) .snd)
    (guard_re (Primrec.snd.comp hq) .snd (Primrec.fst.comp hq))

theorem lower_graph (hg : Enumerable g) :
    ∃ A : ℕ → ℕ → ℕ → Prop, REPred (fun p : ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2) ∧
      ∀ {e F p}, Program algebraicNames.val g e F p →
        (∀ n k, A e n k → ∀ z, 0 < ‖z‖ → ‖z‖ < 1 / ((n:ℝ)+1) →
          ‖z‖^k ≤ ‖p.partialSum (k+1) z‖) ∧
        (Isolated F → ∃ n k, A e n k) := by
  refine ⟨Certified g,certified_re hg,fun {e F p} hp => ⟨?_,?_⟩⟩
  · rintro n k ⟨T,hT,hG⟩ z hz ht
    rw [← hp.eval_table hT]
    exact hG.sound z hz ht
  · intro hi
    obtain ⟨k,T,n,hT,hG⟩ := guard_exists hp hi
    exact ⟨n,k,T,hT,hG⟩

theorem isolation_exact (hg : Enumerable g) {D : ℕ → Prop} {X : ℕ → Pt → Pt}
    (h : ∀ e, D e → ∃ p, Program algebraicNames.val g e (X e) p) :
    Upper REPred D (fun e => Isolated (X e)) := by
  obtain ⟨A,ha,hA⟩ := lower_graph hg
  have hh := Index.project_enumerable (P := fun z : ℕ × ℕ => fun k => A z.1 z.2 k)
    (Euler.pre ha ((Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair .snd)))
  refine ⟨fun e => ∃ n k, A e n k,
    Index.project_enumerable (P := fun e n => ∃ k, A e n k) hh,fun e he => ?_⟩
  obtain ⟨p,hp⟩ := h e he
  refine ⟨?_,(hA hp).2⟩
  rintro ⟨n,k,hk⟩
  exact sound hp.expansion hp.zero (n := k)
    ⟨1/((n:ℝ)+1),by positivity,fun z hz ht => by
      rw [one_mul]
      exact (hA hp).1 n k hk z hz ht⟩

end Plane.Isolates
