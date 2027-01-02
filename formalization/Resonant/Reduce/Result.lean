module
public import Resonant.Reduce.Assemble

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem exactReduction (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) (B : ℝ) (hB : 0 < B) (M : ℕ) (θ : ℝ) (ho : Orders M θ)
    (L : ℝ) (hL : 0 < L) (hm : L < m₀ M θ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ReductionAt d D U B M θ L h := by
  -- The argument also works for an empty label or without a positivity assumption on B.
  clear hne hB
  let P : Folds.Base N := ⟨d,hd⟩
  filter_upwards [Zoom.smoothN hU.1,Reduce.class_small hd hv hD hU ho B hm,
    Reduce.nearby_sign hd hv hD hU hL,eventually_mem_nhdsWithin] with h hr hs hh hp
  exact Reduce.reduction P hD hp hr.1 hr.2 hs hh

end Corner

