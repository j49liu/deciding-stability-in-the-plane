import Plane.AlgebraicSeriesDisk

/-! # Enumerating absolute remainder estimates -/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler Euler.Net Focal.Exact ChooseRay

variable {α : Type} [Primcodable α] {g : Isolates.Graph} {u : Disk}
  {e k d N M C : α → ℕ} {a : α → Isolates.Coeff}

private theorem vector_re (ha : Primrec a) (hM : Primrec M) :
    REPred (fun x => ‖vector (a x)‖ < M x) := by
  have hn := Known.nat algebraicNames hM
  have hl := Known.code algebraicNames (Primrec.fst.comp ha)
  have hr := Known.code algebraicNames (Primrec.snd.comp ha)
  apply (both (both (hn.neg.lt_re hl) (hl.lt_re hn))
    (both (hn.neg.lt_re hr) (hr.lt_re hn))).of_eq
  intro x
  rw [norm_point,max_lt_iff,abs_lt,abs_lt]
  rfl

theorem box_re (hg : Isolates.Enumerable g) (he : Primrec e) (hN : Primrec N) (hM : Primrec M) :
    REPred (fun x => Box g (e x) (N x) (M x)) := by
  unfold Box
  apply enum_all hN
  apply enum_all (hN.comp .fst)
  apply enum_exists
  have hz := Primrec.fst (α := (α × ℕ) × ℕ) (β := Isolates.Coeff)
  have hw := Primrec.fst.comp hz
  have hp := Primrec.fst.comp hw
  unfold Isolates.Enumerable at hg
  have hs := Euler.pre hg ((he.comp hp).pair ((Primrec.snd.comp hw).pair
    ((Primrec.snd.comp hz).pair .snd)))
  exact both hs (vector_re .snd (hM.comp hp))

theorem cost_pr (hd : Primrec d) (hN : Primrec N) (hM : Primrec M) (hk : Primrec k) :
    Primrec (fun x => cost (d x) (N x) (M x) (k x)) :=
  Primrec.nat_mul.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hN hN) hM))
    (Series.pow_pr.comp (Primrec.succ.comp hd) (Primrec.succ.comp hk))

theorem tails_re (hg : Isolates.Enumerable g) (hu : Disk.Enumerable u) :
    Tails.Enumerable (tails g u) := by
  unfold Tails.Enumerable tails
  apply enum_exists
  apply enum_exists
  have hz := Primrec.fst (α := (ℕ × ℕ × ℕ × ℕ) × ℕ) (β := ℕ)
  have hN := Primrec.snd.comp hz
  have hw := Primrec.fst.comp hz
  have he := Primrec.fst.comp hw
  have hk := Primrec.fst.comp (Primrec.snd.comp hw)
  have hv := Primrec.snd.comp (Primrec.snd.comp hw)
  have hd := Primrec.fst.comp hv
  have hC := Primrec.snd.comp hv
  unfold Disk.Enumerable at hu
  have hup := pre hu (he.pair (hd.pair hN))
  have hb := box_re hg he hN .snd
  have hc := (Primrec.eq.comp (cost_pr hd hN .snd hk) hC).computablePred.to_re
  exact both hup (both hb hc)

def disk (P : Program) : Disk := fun e d N => d = 0 ∧ P.cutoff e 1 1 N

theorem disk_re (P : Program) : Disk.Enumerable (disk P) :=
  both (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 0)).computablePred.to_re
    (pre P.cutoff_re (Primrec.fst.pair ((Primrec.const 1).pair
      ((Primrec.const 1).pair (Primrec.snd.comp .snd)))))

variable {P : Program} {j : ℕ} {A : Index → Pt} {F : Pt → Pt}

theorem Named.germ (h : Named P j A F) : Germ P.coeff (disk P) j A F := by
  refine ⟨h.toCoefficients,h.zero,?_,?_⟩
  · obtain ⟨N,hN⟩ := h.stop 1 1 one_pos
    exact ⟨0,N,rfl,hN⟩
  · rintro _ N ⟨rfl,hN⟩
    refine ⟨fun s hs => ?_,fun z _ => h.represents z⟩
    simpa [rad] using (h.tail 1 1 one_pos N hN s hs).trans (show (1:ℝ)/2^1 ≤ 1 by norm_num)

theorem Name.data (h : Name P j F) :
    ∃ p, Isolates.Program algebraicNames.val P.coeff j F p ∧
      Tails.Bounds (tails P.coeff (disk P)) j F p := by
  obtain ⟨A,hA⟩ := h
  exact ⟨series A,hA.germ.program,hA.germ.bounds⟩

end Plane.AlgebraicSeries
