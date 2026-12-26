import Plane.CubeSineTree

/-! # Certified point values by recursive interval evaluation -/
noncomputable section
namespace Plane.Euler.Cube.SineCode
open Scalar.Numeric Filter

variable {n : ℕ}

private def literal (k : ℕ) : QCode :=
  if k % 2 = 0 then natQ (k/2) else negQ (natQ (k/2+1))

private theorem literal_pr : Primrec literal := by
  have hh := Primrec.nat_div.comp Primrec.id (.const 2)
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0))
    (natQ_pr.comp hh) (negQ_pr.comp (natQ_pr.comp (Primrec.succ.comp hh)))

private theorem literal_val (z : ℤ) : val (literal (Encodable.encode z)) = z := by
  cases z with
  | ofNat k =>
    change val (literal (2*k)) = _
    have he : 2*k % 2 = 0 := by omega
    simp [literal,he]
  | negSucc k =>
    change val (literal (2*k+1)) = _
    have hh : (2*k+1) / 2 = k := by omega
    simp [literal,hh]

private def entry (n i j : ℕ) := (List.ofFn (unpack n i)).getD j (natQ 0)

private theorem entry_pr (n : ℕ) : Primrec₂ (entry n) := by
  have hu := Primrec.list_ofFn (f := fun j i => unpack n i j)
    (fun j => Primrec.fin_app.comp (unpack_pr n) (.const j))
  exact ((Primrec.list_getD (natQ 0)).comp (hu.comp .fst) .snd).to₂

private theorem entry_coord (i : ℕ) (j : Fin n) : entry n i j.val = unpack n i j := by
  have hj : j.val < (List.ofFn (unpack n i)).length := by simp
  rw [entry,List.getD_eq_getElem _ _ hj,List.getElem_ofFn]

def sample (n : ℕ) : Rules (ℕ × ℕ) Box where
  const k := Box.pt (literal k)
  coord p j := Box.pt (entry n p.1 j)
  add := Box.add
  mul := Box.mul
  sin p u := Box.sin u p.2

theorem sample_pr (n : ℕ) : Primrec₂ (sample n).run :=
  (sample n).prim (Box.pt_pr.comp literal_pr)
    (Box.pt_pr.comp ((entry_pr n).comp (Primrec.fst.comp .fst) .snd)).to₂
    Box.add_pr Box.mul_pr (Box.sin_pr.comp .snd (Primrec.snd.comp .fst)).to₂

theorem certifies (a : Expr n) (i : ℕ) :
    (∀ k, Box.Valid ((sample n).run (i,k) a.code) →
      Box.Contains ((sample n).run (i,k) a.code) (a.eval (pt n i))) ∧
    Box.Converges (fun k => (sample n).run (i,k) a.code) atTop (a.eval (pt n i)) := by
  induction a with
  | const z =>
    simp only [Rules.run_const,Expr.eval]
    rw [← literal_val z]
    exact ⟨fun _ _ => Box.pt_contains _,Box.const_converges _⟩
  | coord j =>
    simp only [Rules.run_coord,Expr.eval,show (sample n).coord =
      fun p j => Box.pt (entry n p.1 j) from rfl,entry_coord]
    exact ⟨fun _ _ => Box.pt_contains _,Box.const_converges _⟩
  | add a b ha hb =>
    simp only [Rules.run_add,Expr.eval]
    refine ⟨fun k hk => ?_,ha.2.add hb.2⟩
    change Box.Valid (Box.add _ _) at hk
    simp only [Box.Valid,Box.add,Bool.and_eq_true] at hk
    exact (ha.1 _ hk.1).add (hb.1 _ hk.2)
  | mul a b ha hb =>
    simp only [Rules.run_mul,Expr.eval]
    refine ⟨fun k hk => ?_,ha.2.mul hb.2⟩
    change Box.Valid (Box.mul _ _) at hk
    simp only [Box.Valid,Box.mul,Bool.and_eq_true] at hk
    exact (ha.1 _ hk.1).mul (hb.1 _ hk.2)
  | sin a ha =>
    simp only [Rules.run_sin,Expr.eval]
    refine ⟨fun k hk => ?_,ha.2.sin tendsto_id⟩
    apply Box.Contains.sin _ hk
    apply ha.1
    change Box.Valid (Box.sin _ _) at hk
    simp only [Box.Valid,Box.sin,Bool.and_eq_true] at hk
    exact hk.1

def point (n e d i j : ℕ) := ∀ a : Fin n, ∃ k,
  Net.ready ((sample n).run (i,k) (read n e a)) d ∧
  ((sample n).run (i,k) (read n e a)).1 = unpack n j a

theorem point_re (n : ℕ) :
    REPred (fun p : ℕ × ℕ × ℕ × ℕ => point n p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  apply all_re
  intro a
  apply enum_exists
  have he := Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ)
  have hd := Primrec.fst.comp (Primrec.snd.comp he)
  have ht := Primrec.snd.comp (Primrec.snd.comp he)
  have hb := (sample_pr n).comp ((Primrec.fst.comp ht).pair .snd)
    (Primrec.fin_app.comp ((read_pr n).comp (Primrec.fst.comp he)) (.const a))
  exact ((Net.ready_pr.comp hb hd).and (Primrec.eq.comp (Primrec.fst.comp hb)
    (Primrec.fin_app.comp ((unpack_pr n).comp (Primrec.snd.comp ht)) (.const a)))).computablePred.to_re

theorem get_point (p : System n) {d : ℕ} (hd : 0 < d) (i : ℕ) :
    ∃ j, point n (code p) d i j := by
  have hv (a : Fin n) : ∃ k, Net.ready ((sample n).run (i,k) (p a).code) d := by
    have h := (certifies (p a) i).2
    have hp : (0:ℝ) < val (Net.rat 1 d) := by rw [Net.rat_val]; positivity
    exact (h.good.and ((h.radius.eventually_lt_const hp).mono fun _ hn =>
      (ltQ_iff _ _).mpr hn)).exists
  choose k hk using hv
  refine ⟨encode (fun a => ((sample n).run (i,k a) (p a).code).1),fun a => ?_⟩
  rw [read_code,unpack_encode]
  exact ⟨_,hk a,rfl⟩

theorem approx (p : System n) {d i j : ℕ} (hd : 0 < d) (h : point n (code p) d i j) :
    ‖pt n j - field p (pt n i)‖ ≤ (1:ℝ)/d := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  obtain ⟨k,hk,he⟩ := h a
  rw [read_code] at hk he
  change |val (unpack n j a) - (p a).eval (pt n i)| ≤ _
  rw [← he,abs_sub_comm]
  apply ((certifies (p a) i).1 k hk.1).trans
  simpa only [Net.rat_val,Nat.cast_one] using ((ltQ_iff _ _).mp hk.2).le

end Plane.Euler.Cube.SineCode
