import Plane.ProbeWindowCode
import Plane.ProbeWindowSquare

/-!
# Equivalence of the compact check and a genuine rational return certificate

The live predicates precede every observation of the orbit. Thus the
pointwise test never needs a value of a solution outside its domain.
-/
noncomputable section
namespace Plane.Probe.Window
open Euler.Net Plane.Cycle Set

variable (f : Evolution ℂ) (F : ℂ → ℂ) (U : Set ℂ)

theorem check_iff (c : Tuple) :
    Cert f F U (toCode c) ↔ ∀ x : Pt, ‖x‖ ≤ 1 → Check f F U c x := by
  rw [cert_iff]
  constructor
  · intro h x hx
    have hw := h.window _ (r_mem c hx)
    have hc : Guard c := ⟨hw.pos,hw.order⟩
    have ht := t_mem hc hx
    have hl := (hw.arc _ (show t c x ∈ Icc 0 (b c) from
      ⟨hc.1.le.trans ht.1,ht.2⟩)).1
    refine ⟨hc,hw.base,hw.direction,hw.arc _ (s_mem hc hx),
      ⟨(hw.arc _ ⟨hc.1.le,hc.2.le⟩).1,hw.start⟩,
      ⟨(hw.arc _ (right_mem_Icc.mpr (hc.1.trans hc.2).le)).1,hw.stop⟩,
      ⟨hl,hw.normal _ ht⟩,?_,?_⟩
    · simpa only [Left,Bool.false_eq_true,ite_false] using h.left (t c x) ht
    · simpa only [Right,ite_true] using h.right (t c x) ht
  · intro h
    have hc := (h 0 (by simp)).1
    have hb (x : Pt) (hx : ‖x‖ ≤ 1) := (h x hx).2
    unfold Body at hb
    dsimp only at hb
    constructor
    · intro w hw
      obtain ⟨x,hx,he,_⟩ := window_cover hw (left_mem_Icc.mpr hc.2.le)
      obtain ⟨hbase,hd,_,hstart,hstop,_⟩ := hb x hx
      rw [he] at hbase hd hstart hstop
      refine ⟨hc.1,hc.2,hbase,hd,?_,hstart.2,hstop.2,?_⟩
      · intro v hv
        obtain ⟨y,hy,hy',hy''⟩ := arc_cover hw hv
        rw [← hy',← hy'']
        exact (hb y hy).2.2.1
      · intro v hv
        obtain ⟨y,hy,hy',hy''⟩ := window_cover hw hv
        rw [← hy',← hy'']
        exact (hb y hy).2.2.2.2.2.1.2
    · intro v hv
      obtain ⟨x,hx,_,he⟩ := window_cover (c := c) left_mem_uIcc hv
      rw [← he]
      simpa only [Left,Bool.false_eq_true,ite_false] using (hb x hx).2.2.2.2.2.2.1
    · intro v hv
      obtain ⟨x,hx,_,he⟩ := window_cover (c := c) right_mem_uIcc hv
      rw [← he]
      simpa only [Right,ite_true] using (hb x hx).2.2.2.2.2.2.2

theorem detected_iff :
    Detected f F U ↔ ∃ c : Tuple, ∀ x : Pt, ‖x‖ ≤ 1 → Check f F U c x := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨ofCode k,(check_iff f F U _).mp (by simpa only [toCode_ofCode])⟩
  · rintro ⟨c,hc⟩
    exact ⟨toCode c,(check_iff f F U _).mpr hc⟩

end Plane.Probe.Window
