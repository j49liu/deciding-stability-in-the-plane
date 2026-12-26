import Plane.CubeSineTree

/-! # Recognizing the well-formed formula codes -/
noncomputable section
namespace Plane.Euler.Cube.SineCode
variable {n : ℕ}

private def canonical : Rules ℕ ℕ where
  const z := Nat.pair 0 z
  coord m i := if i < m then Nat.pair 1 i else 0
  add a b := Nat.pair 2 (Nat.pair a b)
  mul a b := Nat.pair 3 (Nat.pair a b)
  sin _ a := Nat.pair 4 a

private theorem canonical_pr : Primrec₂ canonical.run :=
  canonical.prim (Primrec₂.natPair.comp (.const 0) .id)
    (Primrec.ite (Primrec.nat_lt.comp .snd .fst) (Primrec₂.natPair.comp (.const 1) .snd)
      (.const 0)).to₂
    (Primrec₂.natPair.comp (.const 2) (Primrec₂.natPair.comp .fst .snd)).to₂
    (Primrec₂.natPair.comp (.const 3) (Primrec₂.natPair.comp .fst .snd)).to₂
    (Primrec₂.natPair.comp (.const 4) .snd).to₂

private theorem canonical_expr (a : Expr n) : canonical.run n a.code = a.code := by
  induction a with
  | const z => rw [Rules.run_const]; rfl
  | coord i => rw [Rules.run_coord]; simp [canonical,Expr.code,i.isLt]
  | add _ _ ha hb => rw [Rules.run_add,ha,hb]; rfl
  | mul _ _ ha hb => rw [Rules.run_mul,ha,hb]; rfl
  | sin _ ha => rw [Rules.run_sin,ha]; rfl

private theorem integer (k : ℕ) : ∃ z : ℤ, Encodable.encode z = k := by
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · exact ⟨.ofNat (k/2),show 2*(k/2) = k by omega⟩
  · exact ⟨.negSucc (k/2),show 2*(k/2)+1 = k by omega⟩

private theorem canonical_decodes (n e : ℕ) : ∃ a : Expr n, a.code = canonical.run n e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    let j := e.unpair.1
    let k := e.unpair.2
    have hjk : j + k ≤ e := Nat.unpair_add_le e
    have he : canonical.run n e =
        if j = 0 then Nat.pair 0 k else
        if j = 1 then (if k < n then Nat.pair 1 k else 0) else
        if j = 2 then Nat.pair 2 (Nat.pair
          ((canonical.table n e).getD k.unpair.1 default) ((canonical.table n e).getD k.unpair.2 default)) else
        if j = 3 then Nat.pair 3 (Nat.pair
          ((canonical.table n e).getD k.unpair.1 default) ((canonical.table n e).getD k.unpair.2 default)) else
        Nat.pair 4 ((canonical.table n e).getD k default) := rfl
    rw [he]
    split
    · obtain ⟨z,hz⟩ := integer k
      exact ⟨.const z,by rw [Expr.code,hz]⟩
    have hs : k < e := by omega
    have ht := Nat.unpair_add_le k
    rw [canonical.lookup n (i := k.unpair.1) (by omega),
      canonical.lookup n (i := k.unpair.2) (by omega),canonical.lookup n hs]
    split
    · split
      · next h => exact ⟨.coord ⟨k,h⟩,rfl⟩
      · exact ⟨.const 0,rfl⟩
    obtain ⟨a,ha⟩ := ih k.unpair.1 (by omega)
    obtain ⟨b,hb⟩ := ih k.unpair.2 (by omega)
    rw [← ha,← hb]
    split
    · exact ⟨a.add b,rfl⟩
    split
    · exact ⟨a.mul b,rfl⟩
    obtain ⟨c,hc⟩ := ih k hs
    exact ⟨c.sin,by rw [Expr.code,hc]⟩

def parse (n e : ℕ) : System n := fun i => (canonical_decodes n (read n e i)).choose

theorem parse_code (p : System n) : parse n (code p) = p := by
  funext i
  apply Expr.code_injective
  exact (canonical_decodes n (read n (code p) i)).choose_spec.trans
    (by rw [read_code]; exact canonical_expr _)

theorem parsed_pr (n : ℕ) : Primrec (fun e => code (parse n e)) := by
  apply code_pr
  intro j
  apply (canonical_pr.comp (.const n) (Primrec.fin_app.comp (read_pr n) (.const j))).of_eq
  intro e
  exact (canonical_decodes n (read n e j)).choose_spec.symm

theorem grammar (n : ℕ) : PrimrecPred (fun e => ∃ p : System n, code p = e) := by
  apply (Primrec.eq.comp (parsed_pr n) .id).of_eq
  intro e
  exact ⟨fun h => ⟨_,h⟩,by rintro ⟨p,rfl⟩; rw [parse_code]; rfl⟩

end Plane.Euler.Cube.SineCode
