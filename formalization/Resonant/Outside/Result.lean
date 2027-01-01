module
public import Resonant.Outside.Crowd

/-! Corollary 5.2. Choose the whole solution family first, before
fixing any of the bounds defining a layer class. -/
public section
namespace Corner
open Set Filter MeasureTheory Topology Outside
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem indexOneOutside (d : Data N) (hd : Geometry d) (hN : N ≤ 5) :
    OneOutside d := by
  obtain ⟨c,hc,C,_,D,_,U,v,ha⟩ := uniform_pair hd hN
  refine ⟨fun h => U h - v h,ha.mono fun _ s => ⟨s.solves,s.index⟩,?_⟩
  intro B _ M θ ho
  obtain ⟨k,hk⟩ := finite_capacity hd hc D B
  filter_upwards [ha,crowd hd hc k B ho] with h s hm
  intro hclass
  exact hk s hclass (hm _ hclass (s.dip hd))

end Corner
