import Plane.CubePad

/-! # Expanding a cylindrical table into the full cube grid -/
noncomputable section
namespace Plane.Euler.Cube
open Pad (Axis Extra component)
open Net (Pt)
open Scalar.Numeric
variable {n : ℕ}

def readDigit (i : Axis n) (r m j : ℕ) :=
  digit (2*(r*m)+1) j ((label n).symm i).val

def cell : Axis n → ℕ → ℕ → ℕ → ℕ
  | .inl _, r,m,j => Nat.pair (readDigit (n := n) (.inl 0) r m j)
      (readDigit (n := n) (.inl 1) r m j)
  | .inr k, r,m,j => Nat.pair (readDigit (n := n) (.inr k) r m j) (r*m)

theorem cell_pr {α : Type} [Primcodable α] {r m j : α → ℕ} (i : Axis n)
    (hr : Primrec r) (hm : Primrec m) (hj : Primrec j) :
    Primrec (fun a => cell i (r a) (m a) (j a)) := by
  have hb := Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp hr hm))
  have h (k : Axis n) : Primrec (fun a => readDigit k (r a) (m a) (j a)) :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp hj (Net.Series.pow_pr.comp hb (.const _))) hb
  cases i with
  | inl => exact Primrec₂.natPair.comp (h _) (h _)
  | inr => exact Primrec₂.natPair.comp (h _) (Primrec.nat_mul.comp hr hm)

theorem cell_lt (i : Axis n) (r m j : ℕ) : cell i r m j < Net.count r 1 m := by
  have hh (p : Axis n) : readDigit p r m j ≤ 2*(r*m) :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  cases i with
  | inl =>
    exact (Nat.pair_lt_max_add_one_sq _ _).trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le (hh _) (hh _))) 2)
  | inr k =>
    exact (Nat.pair_lt_max_add_one_sq _ _).trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le (hh _) (by omega))) 2)

theorem cell_point (i : Axis n) (r m j : ℕ) (hm : 0 < m) :
    Net.pt (Net.net r 1 m (cell i r m j)) =
      Pad.projection i (blocks n (pt (2+n) (net (2+n) r 1 m j))) := by
  let x := blocks n (pt (2+n) (net (2+n) r 1 m j))
  have hx (p : Axis n) : component p x = val (Net.coord r 1 m (readDigit p r m j)) := by
    unfold x
    rw [blocks_component,net_val]
    rfl
  funext k
  cases i with
  | inl a =>
    fin_cases k
    · change Net.pt _ 0 = x.1 0
      rw [cell,Net.pt_zero,Net.net,Net.unpack_encode,Nat.unpair_pair]
      exact (hx (.inl 0)).symm
    · change Net.pt _ 1 = x.1 1
      rw [cell,Net.pt_one,Net.net,Net.unpack_encode,Nat.unpair_pair]
      exact (hx (.inl 1)).symm
  | inr a =>
    fin_cases k
    · change Net.pt _ 0 = x.2 a
      rw [cell,Net.pt_zero,Net.net,Net.unpack_encode,Nat.unpair_pair]
      exact (hx (.inr a)).symm
    · change Net.pt _ 1 = 0
      rw [cell,Net.pt_one,Net.net,Net.unpack_encode,Nat.unpair_pair]
      simp [Net.coord_val one_pos hm]

def expand (i : Axis n) (r m : ℕ) (T : List QCode) : List QCode :=
  (List.range (count (2+n) r 1 m)).map (fun j => T.getD (cell i r m j) (natQ 0))

theorem expand_pr (i : Axis n) :
    Primrec (fun p : ℕ × ℕ × List QCode => expand i p.1 p.2.1 p.2.2) := by
  have hr := Primrec.fst (α := ℕ) (β := ℕ × List QCode)
  have hm := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × List QCode))
  have ht := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × List QCode))
  have hk := (count_pr (2+n)).comp (hr.pair ((Primrec.const 1).pair hm))
  exact Primrec.list_map (Primrec.list_range.comp hk)
    ((Primrec.list_getD (natQ 0)).comp (ht.comp .fst)
      (cell_pr i (hr.comp .fst) (hm.comp .fst) .snd)).to₂

theorem expand_table {i : Axis n} {f : Pt × Extra n → ℝ} {r d m : ℕ} {T : List QCode}
    (h : Pad.Table i f r d m T) :
    Data.Tabulates (f ∘ blocks n) r d m (expand i r m T) := by
  refine ⟨h.1,by simp [expand],fun x hx => ⟨?_,?_⟩⟩
  · obtain ⟨j,hj,hxj⟩ := cover (2+n) r 1 m one_pos h.1 x (by simpa using hx)
    exact ⟨j,by simpa [expand] using hj,hxj.trans_lt
      (div_lt_div_of_pos_right one_lt_two (Nat.cast_pos.mpr h.1))⟩
  intro j hj hxj
  have hj' : cell i r m j < T.length := by rw [h.2.1]; exact cell_lt _ _ _ _
  unfold expand at hj ⊢
  rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hj']
  apply (h.2.2 (blocks n x) (by simpa using hx)).2 _ hj'
  rw [cell_point i r m j h.1,← map_sub,← map_sub]
  apply (Pad.projection_norm _ _).trans
  rw [LinearIsometryEquiv.norm_map]
  exact hxj

end Plane.Euler.Cube
