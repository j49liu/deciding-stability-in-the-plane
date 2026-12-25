import Plane.EventLattice

/-!
# Evaluating the label and the penalty on a dense curve

Each coordinate has its own harmonic. Simultaneous approximation of
the distinguished coordinate, the integer witnesses and the slack
variable gives the zero-penalty target in the closure of the image.
-/

noncomputable section
namespace Plane.Return.Focus.Lattice
open Scalar Scalar.Penalty Real Plane.Score Set

variable {m : ℕ} {F : ℕ → (Coordinates m → ℝ) → ℝ}

def path (x : ℝ) (i : Inputs m) := harmonic (Fintype.equivFin _ i).val x

theorem dense (m : ℕ) : DenseRange (path (m := m)) := by
  let l (i : Inputs m) := (Fintype.equivFin _ i).val
  have hi : Function.Injective l := Fin.val_injective.comp (Fintype.equivFin _).injective
  obtain ⟨C,_,hap⟩ := approximate_harmonics l hi (Fintype.card (Inputs m))
    (fun i => (Fintype.equivFin _ i).isLt)
  rw [Metric.denseRange_iff]
  intro X ε hε
  obtain ⟨T,hT⟩ := exists_gt (max 1 (max ‖X‖ (C/ε)))
  rw [max_lt_iff,max_lt_iff] at hT
  obtain ⟨R,_,hr⟩ := hap X T hT.1.le hT.2.1.le
  refine ⟨R,?_⟩
  rw [dist_comm,dist_eq_norm]
  refine hr.trans_lt ((div_lt_iff₀ (zero_lt_one.trans hT.1)).mpr ?_)
  rw [mul_comm]
  exact (div_lt_iff₀ hε).mp hT.2.2

theorem path_sine (i : Inputs m) :
    Sine (fun _ (z : Fin 2 → ℝ) => path (z 0) i) :=
  (Sine.coord 0).mul (((Sine.coord 0).pow (2*(Fintype.equivFin _ i).val+1)).sin (by simp))

theorem marker_sine {ι : Type} (g : (ι → ℝ) → Inputs m → ℝ)
    (hg : ∀ i, Sine (fun _ z => g z i)) :
    Sine (fun _ z => marker (g z)) := by
  simp only [marker,label,point_eq]
  exact ((hg (some none)).pow 2).mul
    (((hg (some none)).pow 2).add ((hg (some (some none))).pow 2))

theorem penalty_sine (hF : PolynomialSubst F) (K d : ℕ)
    {ι : Type} (g : (ι → ℝ) → Inputs m → ℝ)
    (hg : ∀ i, Sine (fun _ z => g z i)) (hz : g 0 = 0) :
    Sine (fun e z => penalty K d F e (g z)) := by
  let G (i : Coordinates m) (z : ι → ℝ) := point (g z) i
  have hp (i : Coordinates m) : Sine (fun _ => G i) := by
    simp only [G,point_eq]
    exact (hg (some i)).pow 2
  have hs : Sine (fun _ z => ∑ i, G i z ^ 2) :=
    Sine.sum (F := fun i _ z => G i z ^ 2) Finset.univ (fun i _ => (hp i).pow 2)
  have hw : Sine (fun e z => weight K d e (point (g z))) := by
    change Sine (fun e z => (K : ℝ) * (5 + e + 2 * ∑ i, G i z ^ 2) ^ d)
    simpa using (Sine.cast K).mul ((((Sine.const 5).add Sine.param).add
      ((Sine.const 2).mul hs)).pow d)
  have hu : Sine (fun _ z => guard (g z)) := by
    simpa [guard,G] using (((Sine.const 1).sub
      ((Sine.const 4).mul (((hp none).sub (Sine.const 3)).pow 2))).sub ((hg none).pow 2))
  have ht := Sine.sum (F := fun i e z =>
    (weight K d e (point (g z)) * sin (G i z))^2) Finset.univ
    (fun i _ => (hw.mul ((hp i).sin (by simp [G,hz,point_eq]))).pow 2)
  exact ((hu.pow 2).add ((hw.mul (hF G hp)).pow 2)).add ht

theorem target (hF : PolynomialSubst F) (K d e : ℕ) {k : Option (Fin m) → ℕ}
    (hk : F e (Penalty.lattice k) = 0) :
    (π^2*((k none:ℝ)+1), (0:ℝ)) ∈ closure (range fun x =>
      (marker (path (m := m) x),penalty K d F e (path x))) := by
  let φ (X : Inputs m → ℝ) := (marker X,penalty K d F e X)
  have h₁ : Continuous (marker (m := m)) := continuousOn_univ.mp
    ((marker_sine (m := m) id Sine.coord).analytic 0).continuousOn
  have h₂ : Continuous (penalty K d F e) := continuousOn_univ.mp
    ((penalty_sine hF K d id Sine.coord rfl).analytic e).continuousOn
  have hc : Continuous φ := h₁.prodMk h₂
  have he : φ (exactPoint k) = (π^2*((k none:ℝ)+1), (0:ℝ)) := by
    simp only [φ,penalty_exact hk,marker,point_exact,label_lattice]
  rw [← he,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := exactPoint k)) ε hε
  obtain ⟨x,hx⟩ := Metric.denseRange_iff.mp (dense m) (exactPoint k) δ hδ
  exact ⟨φ (path x),⟨x,rfl⟩,by rw [dist_comm]; exact hd (by rwa [dist_comm])⟩

end Plane.Return.Focus.Lattice
