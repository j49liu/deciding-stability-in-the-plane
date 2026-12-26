import Plane.CircuitTerminal
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Gluing local comparisons on a line of directions

The value on the central direction of a chart need not be known.
Two labels on overlapping punctured intervals agree at every ordinary
point of the overlap.
-/
noncomputable section
namespace Plane.Foliate.Circuit
open Filter Topology Set
variable {α : Type*} {g : ℝ → α} {x y : ℝ} {a b : α}

def Around (g : ℝ → α) (x : ℝ) (a : α) := ∀ᶠ t in 𝓝[≠] x, g t = a

theorem Around.unique (h : Around g x a) (k : Around g x b) : a = b := by
  obtain ⟨_,hu,hv⟩ := (h.and k).exists
  exact hu.symm.trans hv

theorem Around.nearby (h : Around g x a) : ∀ᶠ y in 𝓝 x, Around g y a := by
  have he := eventually_nhdsWithin_iff.mp h
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  by_cases hxy : y = x
  · rwa [hxy]
  filter_upwards [hy.filter_mono nhdsWithin_le_nhds,
    (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem hxy).filter_mono
      nhdsWithin_le_nhds] with t ht htx
  exact ht htx

theorem glue (h : ∀ x > 0, ∃ k, Around g x k)
    (ha : ∀ᶠ x in 𝓝[>] (0:ℝ), g x = a)
    (hb : ∀ᶠ x in atTop, g x = b) : a = b := by
  classical
  let _ : TopologicalSpace α := ⊥
  let _ : DiscreteTopology α := ⟨rfl⟩
  have : Nonempty α := ⟨a⟩
  choose! k hk using h
  have hc : ContinuousOn k (Ioi 0) := by
    intro x hx
    have hh : ∀ᶠ y in 𝓝[Ioi 0] x, k y = k x := by
      filter_upwards [self_mem_nhdsWithin,(hk x hx).nearby.filter_mono nhdsWithin_le_nhds]
        with y hy he
      exact (hk y hy).unique he
    exact tendsto_const_nhds.congr' (hh.mono fun _ he => he.symm)
  obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr (show 0 < u from hu)
  have hx' : Around g x a := (isOpen_Ioo.eventually_mem hx).filter_mono
    nhdsWithin_le_nhds |>.mono fun _ t => he t
  obtain ⟨v,hv⟩ := eventually_atTop.1 hb
  obtain ⟨y,hy⟩ := exists_gt (max 0 v)
  have hy' : Around g y b := ((lt_mem_nhds ((le_max_right _ _).trans_lt hy) :
    ∀ᶠ t in 𝓝 y, v < t).mono fun _ ht => hv _ ht.le).filter_mono nhdsWithin_le_nhds
  have hy0 := (le_max_left _ _).trans_lt hy
  exact (hx'.unique (hk _ hx.1)).trans ((isPreconnected_Ioi.constant hc hx.1 hy0).trans
    ((hk _ hy0).unique hy'))

end Plane.Foliate.Circuit
