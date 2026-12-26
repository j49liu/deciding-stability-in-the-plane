import Plane.ShearJet

/-! # Removing an exact power of the second coordinate -/

noncomputable section
namespace Plane.Foliate.ShearJet
open Euler Euler.Net Filter Topology AlgebraicSeries BlowupJet
open Resolve (Jet Expansion)

def dropGraph : Isolates.Graph := fun p i j c =>
  machine p.unpair.1 i (j+p.unpair.2) c

theorem dropGraph_re : Isolates.Enumerable dropGraph := by
  have hx := Primrec.fst (α := ℕ) (β := ℕ × ℕ × Isolates.Coeff)
  have hi := Primrec.snd (α := ℕ) (β := ℕ × ℕ × Isolates.Coeff)
  have hp := Primrec.unpair.comp hx
  have hj := Primrec.snd.comp hi
  have h := machine_re
  unfold Isolates.Enumerable at h
  have hd := Euler.pre h ((Primrec.fst.comp hp).pair ((Primrec.fst.comp hi).pair
    ((Primrec.nat_add.comp (Primrec.fst.comp hj) (Primrec.snd.comp hp)).pair
      (Primrec.snd.comp hj))))
  exact hd

def drop (e k : ℕ) := compile dropGraph_re (Nat.pair e k)

theorem drop_pr : Primrec₂ drop :=
  (compile_pr dropGraph_re).comp (Primrec₂.natPair.comp .fst .snd)

variable {e k : ℕ} {A B : Jet} {F G : Pt → Pt}

theorem expansion_unique (ha : Expansion A F) (hb : Expansion B F) : A = B := by
  funext p l
  obtain ⟨i,j⟩ := p
  have hh := Chain.grid (n := i+j) (j := j) (u := fun t => A (i+j-t,t) l)
    (v := fun t => B (i+j-t,t) l) (fun s _ => mul_left_cancel₀
      (by positivity : ((i+j).factorial:ℝ) ≠ 0)
      ((Chain.ray_deriv ha s l (i+j)).symm.trans (Chain.ray_deriv hb s l (i+j)))) (by omega)
  simpa using hh

def delay (k : ℕ) (B : Jet) (p : Index) : Pt :=
  if k ≤ p.2 then B (p.1,p.2-k) else 0

theorem delayed (hg : Expansion B G) (h : ∀ᶠ z in 𝓝 (0:Pt), F z = z 1 ^ k • G z) :
    Expansion (delay k B) F := by
  let push := fun p : Index => (p.1,p.2+k)
  have hi : Function.Injective push := by
    rintro ⟨i,j⟩ ⟨u,v⟩ he
    simpa [push] using he
  filter_upwards [hg,h] with z hz he
  have hn : ∀ p ∉ Set.range push, term (delay k B) z p = 0 := by
    rintro ⟨i,j⟩ h'
    have hj : ¬ k ≤ j := fun hu => h' ⟨(i,j-k),by simp [push,Nat.sub_add_cancel hu]⟩
    simp [term,delay,hj]
  rw [he]
  apply (hi.hasSum_iff hn).mp
  apply (hz.const_smul (z 1 ^ k)).congr_fun
  intro p
  simp [Function.comp_apply,push,term,delay,pow_add,smul_smul]
  rw [mul_comm (z 1 ^ k),mul_assoc]

theorem drop_coeff (he : Coefficients machine e A) (hf : Expansion A F)
    (hg : Expansion B G) (h : ∀ᶠ z in 𝓝 (0:Pt), F z = z 1 ^ k • G z) :
    Coefficients machine (drop e k) B := by
  have ha := expansion_unique hf (delayed hg h)
  apply (BlowupJet.recode dropGraph_re).mpr
  constructor
  · intro i j
    simpa only [dropGraph,Nat.unpair_pair] using he.get i (j+k)
  intro i j c hc
  simp only [dropGraph,Nat.unpair_pair] at hc
  simpa [ha,delay] using he.exactCoeff i (j+k) c hc

end Plane.Foliate.ShearJet
