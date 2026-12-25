import Plane.Exact

/-! # Computing a triangular table by bounded recursion -/
noncomputable section
namespace Plane.Jet
open Scalar.Numeric

theorem read_map {i N : ℕ} (hi : i ≤ N) (f : ℕ → QCode) :
    table ((List.range (N+1)).map f) i = readQ (f i) := by
  have h : i < (List.range (N+1)).length := by simpa using hi
  simp [table,List.getD,List.getElem?_eq_getElem h]

theorem tabulate {α : Type} [Primcodable α]
    (V : α → ℕ → ℕ → ℂ)
    (base : Exact (fun p : α × ℕ => V p.1 0 p.2))
    (step : (α × ℕ × List QCode) × ℕ → ℂ)
    (hs : Exact step)
    (he : ∀ a m l i, (∀ j ≤ i, table l j = V a m j) → step ((a,m,l),i) = V a (m+1) i) :
    Exact (fun p : (α × ℕ) × ℕ => V p.1.1 p.1.2 p.2) := by
  obtain ⟨b,hb,hb'⟩ := base
  obtain ⟨s,hps,hs'⟩ := hs
  let init (p : α × ℕ) := (List.range (p.2+1)).map fun i => b (p.1,i)
  let next (p : α × ℕ) (q : ℕ × List QCode) :=
    (List.range (p.2+1)).map fun i => s ((p.1,q),i)
  let run (p : α × ℕ) (k : ℕ) := Nat.rec (motive := fun _ => List QCode)
    (init p) (fun m l => next p (m,l)) k
  have hi : Primrec init := Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp .snd))
    (hb.comp ((Primrec.fst.comp .fst).pair .snd)).to₂
  have hn : Primrec₂ next := (Primrec.list_map (Primrec.list_range.comp
    (Primrec.succ.comp (Primrec.snd.comp .fst)))
    (hps.comp (((Primrec.fst.comp (Primrec.fst.comp .fst)).pair
      (Primrec.snd.comp .fst)).pair .snd)).to₂).to₂
  have hr : Primrec₂ run := Primrec.nat_rec hi hn
  have hv (a : α) (N m : ℕ) : ∀ i ≤ N, table (run (a,N) m) i = V a m i := by
    induction m with
    | zero =>
      intro i hi
      exact (read_map hi (fun j => b (a,j))).trans (hb' (a,i))
    | succ m ih =>
      intro i hi
      exact (read_map hi (fun j => s ((a,m,run (a,N) m),j))).trans
        ((hs' _).trans (he _ _ _ i (fun j hj => ih j (hj.trans hi))))
  refine ⟨fun p => (run (p.1.1,p.2) p.1.2).getD p.2 (natQ 0),?_,fun p => hv _ _ _ _ le_rfl⟩
  exact (Primrec.list_getD _).comp (hr.comp ((Primrec.fst.comp .fst).pair .snd)
    (Primrec.snd.comp .fst)) .snd

end Plane.Jet
