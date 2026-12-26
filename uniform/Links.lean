import Applications
import Endpoints

/-!
# Composing and reversing coded passages

Each letter carries a positive transit through a graph and a positive
transit through the same graph with arguments exchanged. Reversing a
list exchanges the two transits at every letter. The composition can
then be used as a change of section coordinate in either direction.
-/
noncomputable section
namespace Plane.Uniform.Coded
open Set Filter Topology Return Return.PassageSystem Return.Predictor
open Hilbert16.Interior.Bridge (Code)

theorem LocalCode.mono {a b : ℝ} {p : Passage} (h : LocalCode a p) (hb : b ≤ a) :
    LocalCode b p := by
  obtain ⟨U,g,hU,hg,he⟩ := h
  exact ⟨U,g,hU,hg,fun x hx y hy =>
    he x (Ioo_subset_Ioo_right hb hx) y (Ioo_subset_Ioo_right hb hy)⟩

structure Letter where
  forward : Passage
  backward : Passage
  go : forward.Transit
  back : backward.Transit
  exchange : ∀ x y, forward.graph x y ↔ backward.graph y x
  codes : ∃ a, 0 < a ∧ LocalCode a forward ∧ LocalCode a backward

namespace Letter

def swap (p : Letter) : Letter where
  forward := p.backward
  backward := p.forward
  go := p.back
  back := p.go
  exchange _ _ := (p.exchange _ _).symm
  codes := by
    obtain ⟨a,ha,hf,hb⟩ := p.codes
    exact ⟨a,ha,hb,hf⟩

theorem cancel (p : Letter) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), p.go.val (p.back.val x) = x := by
  filter_upwards [p.back.valid,p.back.small.eventually p.go.valid] with x hx hy
  exact p.forward.unique hy ((p.exchange _ _).mpr hx)

def run : List Letter → ℝ → ℝ
  | [] => id
  | p :: w => run w ∘ p.go.val

def reverse (w : List Letter) := w.reverse.map swap

theorem small (w : List Letter) : Tendsto (run w) (𝓝[>] 0) (𝓝[>] 0) := by
  induction w with
  | nil => exact tendsto_id
  | cons p w ih => exact ih.comp p.go.small

theorem run_append (w v : List Letter) (x : ℝ) : run (w ++ v) x = run v (run w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih => exact ih (p.go.val x)

theorem run_reverse (w : List Letter) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), run w (run (reverse w) x) = x := by
  induction w with
  | nil => exact .of_forall fun _ => rfl
  | cons p w ih =>
    filter_upwards [ih,(small (reverse w)).eventually p.cancel] with x hx hc
    rw [show reverse (p :: w) = reverse w ++ [p.swap] by simp [reverse],run_append]
    change run w (p.go.val (p.back.val (run (reverse w) x))) = x
    rwa [hc]

theorem common (w : List Letter) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ ∀ p ∈ w, LocalCode a p.forward := by
  induction w with
  | nil => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | cons p w ih =>
    obtain ⟨a,ha,hf,_⟩ := p.codes
    obtain ⟨b,hb,ht,hh⟩ := ih
    refine ⟨min a b,lt_min ha hb,(min_le_right _ _).trans ht,fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl|h
    · exact hf.mono (min_le_left _ _)
    exact (hh q h).mono (min_le_right _ _)

/-- The last graph is the identity. This includes the empty word. -/
def system (w : List Letter) : PassageSystem w.length :=
  ⟨fun i => (w.get i).forward,Passage.forward (Ioo 0 1) id⟩

def edges (w : List Letter) (i : Fin w.length) : ((system w).edge i).Transit :=
  (w.get i).go

def closing (w : List Letter) : (system w).last.Transit :=
  Passage.direct zero_lt_one tendsto_id

theorem coordinate (w : List Letter) (x : ℝ) (i : Fin (w.length+1)) :
    coordinates (S := system w) (edges w) x i = run (w.take i.val) x := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [coordinates,Fin.induction_succ,Fin.val_succ,List.take_succ_eq_append_getElem i.isLt,
      run_append]
    exact congrArg (w.get i).go.val ih

theorem circuit_eq (w : List Letter) :
    circuit (S := system w) (edges w) (closing w) = run w := by
  funext x
  change coordinates (S := system w) (edges w) x (Fin.last w.length) = _
  rw [coordinate,Fin.val_last,List.take_length]

end Letter

/-- Two section labels agree after traversing a finite list of coded
graphs at sufficiently small positive arguments. -/
def Linked (f g : ℝ → ℝ) := ∃ w : List Letter, f =ᶠ[𝓝[>] 0] g ∘ Letter.run w

namespace Linked
variable {f g h p : ℝ → ℝ} {a : ℝ}

theorem of_eventuallyEq (he : f =ᶠ[𝓝[>] 0] g) : Linked f g :=
  ⟨[],he⟩

@[refl] theorem refl (f : ℝ → ℝ) : Linked f f := of_eventuallyEq .rfl

@[symm] theorem symm (h : Linked f g) : Linked g f := by
  obtain ⟨w,hw⟩ := h
  refine ⟨Letter.reverse w,?_⟩
  filter_upwards [Letter.run_reverse w,(Letter.small (Letter.reverse w)).eventually hw]
    with x hx he
  exact (congrArg g hx).symm.trans he.symm

theorem trans (h₁ : Linked f g) (h₂ : Linked g h) : Linked f h := by
  obtain ⟨w,hw⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  refine ⟨w ++ v,?_⟩
  filter_upwards [hw,(Letter.small w).eventually hv] with x hx hy
  simp only [Function.comp_apply,Letter.run_append]
  exact hx.trans hy

theorem of_code (ha : 0 < a) (hp : SourceCode (Ioo 0 a) p)
    (hm : StrictMonoOn p (Ioo 0 a)) (hc : ContinuousOn p (Ioo 0 a))
    (ht : Tendsto p (𝓝[>] 0) (𝓝[>] 0)) (he : f =ᶠ[𝓝[>] 0] g ∘ p) :
    Linked f g := by
  obtain ⟨u⟩ := Return.Passage.inverse ha hm hc ht
  let L : Letter :=
    ⟨_,_,Passage.direct ha ht,u,fun _ _ => Iff.rfl,
      a,ha,LocalCode.forward Subset.rfl hp,LocalCode.reverse Subset.rfl hp hm.injOn⟩
  exact ⟨[L],he⟩

theorem word {E : Type*} [NormedAddCommGroup E] {F : Evolution E}
    {P : ℝ → ℝ} {b : ℝ} (h : Linked P id) (s : AnalyticSection F P b)
    (ht : ContinuousOn s.time (Ioo 0 b)) : Word F := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨a,ha,hl,hc⟩ := Letter.common w
  refine ⟨P,b,s,w.length,Letter.system w,Letter.edges w,Letter.closing w,
    ht,?_,a,ha,fun i => hc _ (List.get_mem w i),?_⟩
  · rw [Letter.circuit_eq]
    exact hw
  exact LocalCode.forward (Ioo_subset_Ioo_right hl) Code.var

end Linked
end Plane.Uniform.Coded

#print axioms Plane.Uniform.Coded.Linked.symm
#print axioms Plane.Uniform.Coded.Linked.trans
#print axioms Plane.Uniform.Coded.Linked.of_code
#print axioms Plane.Uniform.Coded.Linked.word
