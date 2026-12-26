import Plane.PassageSystem

/-!
# Positive germs of section transitions

Forward and reversed equations both carry small positive inputs to
small positive outputs. Finitely many such transitions have a common
starting interval on which all graph conditions hold.
-/

noncomputable section
namespace Plane.Return
open Filter Set Topology

namespace Passage

structure Transit (s : Passage) where
  val : ℝ → ℝ
  small : Tendsto val (𝓝[>] 0) (𝓝[>] 0)
  valid : ∀ᶠ x in 𝓝[>] (0:ℝ), s.graph x (val x)

variable {a : ℝ} {p : ℝ → ℝ}

def direct (ha : 0 < a) (hp : Tendsto p (𝓝[>] 0) (𝓝[>] 0)) :
    Transit (forward (Ioo 0 a) p) where
  val := p
  small := hp
  valid := (show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 a from Ioo_mem_nhdsGT ha).mono
    (fun _ hx => ⟨hx,rfl⟩)

/-- Strict ordering and continuity on positive parameters suffice to
traverse the graph in reverse. There is no regularity assumption at zero. -/
theorem inverse (ha : 0 < a) (hp : StrictMonoOn p (Ioo 0 a))
    (hc : ContinuousOn p (Ioo 0 a)) (hl : Tendsto p (𝓝[>] 0) (𝓝[>] 0)) :
    Nonempty (Transit (reverse (Ioo 0 a) p hp.injOn)) := by
  have good : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 a ∧ 0 < p x :=
    (show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 a from Ioo_mem_nhdsGT ha).and
      (hl.eventually self_mem_nhdsWithin)
  obtain ⟨u,hu,hpu⟩ := good.exists
  have hex (y : ℝ) : ∃ x, y ∈ Ioo 0 (p u) → x ∈ Ioo 0 a ∧ p x = y := by
    by_cases hy : y ∈ Ioo 0 (p u)
    · obtain ⟨v,⟨hv,_⟩,hpv⟩ := (good.and
        ((tendsto_nhdsWithin_iff.mp hl).1.eventually (gt_mem_nhds hy.1))).exists
      obtain ⟨x,hx,he⟩ := isPreconnected_Ioo.intermediate_value hv hu hc
        (show y ∈ Icc (p v) (p u) from ⟨hpv.le,hy.2.le⟩)
      exact ⟨x,fun _ => ⟨hx,he⟩⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose q hq using hex
  have ht : ∀ᶠ y in 𝓝[>] (0:ℝ), q y ∈ Ioo 0 a ∧ p (q y) = y :=
    (show ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 (p u) from Ioo_mem_nhdsGT hpu).mono hq
  have hq0 : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < q y := ht.mono (fun _ hy => hy.1.1)
  refine ⟨⟨q,tendsto_nhdsWithin_iff.mpr ⟨?_,hq0⟩,ht⟩⟩
  apply tendsto_order.mpr
  refine ⟨fun _ h => hq0.mono (fun _ hy => h.trans hy),?_⟩
  intro ε hε
  obtain ⟨x,⟨hx,hpx⟩,hx'⟩ := (good.and
    (show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 ε from Ioo_mem_nhdsGT hε)).exists
  filter_upwards [Ioo_mem_nhdsGT hpx,ht] with y hy hy'
  exact ((hp.lt_iff_lt hy'.1 hx).mp (hy'.2.trans_lt hy.2)).trans hx'.2

end Passage

namespace PassageSystem
variable {n : ℕ} {S : PassageSystem n} (T : ∀ i, (S.edge i).Transit) (L : S.last.Transit)

def coordinates (x : ℝ) : Fin (n+1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) x (fun i y => (T i).val y)

def circuit (x : ℝ) : ℝ := L.val (coordinates T x (Fin.last n))

theorem small_coordinates (i : Fin (n+1)) :
    Tendsto (fun x => coordinates T x i) (𝓝[>] 0) (𝓝[>] 0) := by
  induction i using Fin.induction with
  | zero => exact tendsto_id
  | succ i ih =>
    simp only [coordinates,Fin.induction_succ]
    exact (T i).small.comp ih

theorem small_circuit : Tendsto (circuit T L) (𝓝[>] 0) (𝓝[>] 0) :=
  L.small.comp (small_coordinates T _)

theorem close_circuit {P : ℝ → ℝ} (he : P =ᶠ[𝓝[>] 0] circuit T L) : S.Realizes P := by
  have h : ∀ᶠ x in 𝓝[>] 0, ∀ i : Fin n,
      (S.edge i).graph (coordinates T x i.castSucc) (coordinates T x i.succ) := by
    apply eventually_all.mpr
    intro i
    simp only [coordinates,Fin.induction_succ]
    exact (small_coordinates T i.castSucc).eventually (T i).valid
  rw [Realizes,near_iff]
  filter_upwards [h,he,(small_coordinates T (Fin.last n)).eventually L.valid] with x hx he' hl
  exact ⟨coordinates T x,rfl,hx,by rw [he']; exact hl⟩

end PassageSystem
end Plane.Return
