import Plane.CycleLimit
import Plane.WindingTrap

/-! # Local and global stability by strict tests on partial flows -/

namespace Plane.Cycle
open Set Filter Topology Evolution

variable {f b : Evolution ℂ} {F : ℂ → ℂ}

def Isolated (F : ℂ → ℂ) :=
  ∃ R : ℝ, 0 < R ∧ ∀ z, z ≠ 0 → ‖z‖ < R → F z ≠ 0

def SmallHyperbolic (f : Evolution ℂ) (F : ℂ → ℂ) :=
  ∃ R : ℝ, 0 < R ∧ ∀ x, Inside f (Metric.ball 0 R) x → Hyperbolic f F x

def ExitTest (b : Evolution ℂ) (n : ℕ) :=
  ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < 1/(n+1) ∧ b.Exits q (2*q)

def CycleTest (f : Evolution ℂ) (F : ℂ → ℂ) (n : ℕ) :=
  Detected f F (Metric.ball 0 (1/((n:ℝ)+1)))

theorem gas_iff (hc : Continuous F) (hd : f.Solves F) (hr : f.Reverses b)
    (hz : ∀ z, z ≠ 0 → F z ≠ 0) (hs : f.LS)
    (hb : ∀ x, ∃ R, ∀ t ≥ 0, f.live x t → ‖f.run x t‖ ≤ R)
    (hp : ∀ x, x ≠ 0 → f.Returns x → Hyperbolic f F x) :
    f.GAS ↔ ¬ Detected f F univ := by
  constructor
  · intro hg h
    obtain ⟨x,hx,hp',_⟩ := h.sound hd
    exact hg.acyclic x hx hp'
  · intro h
    refine ⟨hs,fun x => ?_⟩
    obtain ⟨R,hR⟩ := hb x
    have ht : f.Trapped x R := fun t ht =>
      ⟨f.continuation x R hR _ ht,hR _ ht (f.continuation x R hR _ ht)⟩
    exact attracted hc hd hr hs ht (fun z hz' _ => hz z hz') fun z hz' _ hp' =>
      h ((hp z hz' hp').changing.detect hc hd hz' isOpen_univ (fun _ _ => trivial))

theorem small_of_not_las (hc : Continuous F) (hd : f.Solves F) (hr : f.Reverses b)
    (hi : Isolated F) (hs : f.LS) (hn : ¬ f.LAS) : f.SmallCycles := by
  obtain ⟨R,hR,hz⟩ := hi
  intro ε hε
  by_contra h
  obtain ⟨r,hr₀,hr'⟩ := exists_between (lt_min hR hε)
  obtain ⟨hrR,hrε⟩ := lt_min_iff.mp hr'
  obtain ⟨δ,hδ,hstay⟩ := hs r hr₀
  refine hn ⟨hs,δ,hδ,fun x hx => ?_⟩
  have ht : f.Trapped x r := fun t ht => ⟨(hstay _ hx _ ht).1,(hstay _ hx _ ht).2.le⟩
  exact attracted hc hd hr hs ht (fun z hz' hle => hz z hz' (hle.trans_lt hrR))
    fun y hy ht' hp => h ⟨y,hy,hp,fun t hu => (ht' t hu).2.trans_lt hrε⟩

theorem small_iff (hc : Continuous F) (hd : f.Solves F) (hp : SmallHyperbolic f F) :
    f.SmallCycles ↔ ∀ n, CycleTest f F n := by
  obtain ⟨R,hR,h⟩ := hp
  constructor
  · intro hs n
    obtain ⟨x,hx,hr,hb⟩ := hs _ (lt_min hR (show 0 < 1/((n:ℝ)+1) by positivity))
    have hu := h x ⟨hx,hr,fun t ht => mem_ball_zero_iff.mpr (lt_min_iff.mp (hb t ht)).1⟩
    exact hu.changing.detect hc hd hx Metric.isOpen_ball
      fun t ht => mem_ball_zero_iff.mpr (lt_min_iff.mp (hb t ht)).2
  · intro hs ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨x,hx,hr,hb⟩ := Detected.sound (hs n) hd
    exact ⟨x,hx,hr,fun t ht => (mem_ball_zero_iff.mp (hb t ht)).trans hn⟩

/-- Under local hyperbolicity the certificates need no separate
winding or multiplier tests. Winding is a geometric consequence of
isolation inside the small disk. -/
theorem local_iff (hc : Continuous F) (hd : f.Solves F) (hr : f.Reverses b)
    (hi : Isolated F) (hp : SmallHyperbolic f F) :
    (f.LS ↔ (∀ n, ExitTest b n) ∨ (∀ n, CycleTest f F n)) ∧
    (f.LAS ↔ (∀ n, ExitTest b n) ∧ ¬ (∀ n, CycleTest f F n)) := by
  rw [← small_iff hc hd hp]
  constructor
  · constructor
    · intro hs
      by_cases ha : f.LAS
      · exact .inl (hr.smallExits_of_las ha)
      · exact .inr (small_of_not_las hc hd hr hi hs ha)
    · rintro (he|hs)
      · exact hr.ls_of_smallExits he
      obtain ⟨R,hR,h⟩ := hi
      exact Winding.trapping hr hd hc hR h hs
  · refine ⟨fun ha => ⟨hr.smallExits_of_las ha,fun hs => hs.not_las ha⟩,?_⟩
    rintro ⟨he,hn⟩
    by_contra h
    exact hn (small_of_not_las hc hd hr hi (hr.ls_of_smallExits he) h)

theorem acyclic_local (hc : Continuous F) (hd : f.Solves F) (hr : f.Reverses b)
    (hi : Isolated F) (hn : ¬f.SmallCycles) :
    (f.LS ↔ f.LAS) ∧ (f.LAS ↔ ∀ n, ExitTest b n) := by
  have ha : f.LS → f.LAS := fun hs => by_contra fun h =>
    hn (small_of_not_las hc hd hr hi hs h)
  exact ⟨⟨ha,And.left⟩,⟨hr.smallExits_of_las,fun h => ha (hr.ls_of_smallExits h)⟩⟩

end Plane.Cycle
