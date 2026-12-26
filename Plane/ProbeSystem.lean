import Plane.ProbeSigns

namespace Plane.Probe
open Euler Euler.Net Scalar Numeric
open Escape (coords)

variable {α β : Type} [Primcodable α] {D : Region α}
  {f : α → Evolution ℂ} {F : α → ℂ → ℂ} {z : α → Pt → ℂ}

def System (D : Region α) (f : α → Evolution ℂ) (F : α → ℂ → ℂ) : Prop :=
  ∃ (o : Oracle) (e : α → ℕ), Primrec e ∧
    ∀ a x, D a x → Accurate o (e a) (pointField (F a)) ∧ (f a).Solves (F a)

theorem System.precomp [Primcodable β] (h : System D f F) {u : β → α} (hu : Primrec u) :
    System (fun b => D (u b)) (fun b => f (u b)) (fun b => F (u b)) := by
  obtain ⟨o,e,he,h⟩ := h
  exact ⟨o,_,he.comp hu,fun b => h (u b)⟩

theorem System.weaken {D' : Region α} (h : System D f F) (hh : ∀ a x, D' a x → D a x) :
    System D' f F := by
  obtain ⟨o,e,he,h⟩ := h
  exact ⟨o,e,he,fun a x hx => h a x (hh a x hx)⟩

theorem K.input [Primcodable β] (h : K D z)
    {u : β → α} (hu : Primrec u) {i d : β → ℕ} (hi : Primrec i) (hd : Primrec d) :
    Tested (fun b => D (u b)) (fun b x => ‖coords (z (u b) x) - pt (i b)‖ < 1/(d b:ℝ)) := by
  have hr := rat_pr.comp (Primrec.const 1) hd
  refine ((h.1.ball hu (Primrec.fst.comp (unpack_pr.comp hi)) hr).and
    (h.2.ball hu (Primrec.snd.comp (unpack_pr.comp hi)) hr)).iff ?_
  intros
  simp [norm_point,max_lt_iff]

theorem K.result [Denumerable β] {R : α → β → Pt → Prop} {j w : β → ℕ}
    (ht : Tested (fun b : α × β => D b.1) (fun b x => R b.1 b.2 x))
    (hj : Primrec j) (hw : Primrec w)
    (hs : ∀ a x, D a x → ∀ b, R a b x → ‖coords (z a x) - pt (j b)‖ ≤ 1/(w b:ℝ))
    (hc : ∀ a x, D a x → ∀ n, 0 < n → ∃ b, R a b x ∧ w b = n) :
    K D z := by
  have h (k : Fin 2) : Known D (fun a x => coords (z a x) k) := by
    let B (p : α × β) : Box := (code k (j p.2),rat 1 (w p.2),true)
    have hB : Primrec B := ((code_pr k).comp (hj.comp .snd)).pair
      ((rat_pr.comp (.const 1) (hw.comp .snd)).pair (.const _))
    refine Known.approx (A := R) ht hB ?_ ?_
    · intro a x hx b hb
      simp only [Box.Contains,B,code_val,rat_val,Nat.cast_one]
      exact (norm_le_pi_norm (coords (z a x)-pt (j b)) k).trans (hs a x hx b hb)
    intro a x hx ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    obtain ⟨b,hb,hb'⟩ := hc a x hx _ (Nat.succ_pos n)
    exact ⟨b,hb,by simpa [B,hb'] using hn⟩
  exact ⟨h 0,h 1⟩

end Plane.Probe
