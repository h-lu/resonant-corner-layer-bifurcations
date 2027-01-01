module
public import Resonant.MeanZoom.Normalized

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c t : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}


lemma diff_lap {i : ι} (hd : Geometry (d.mean (P i))) (ht : r i = t i * h i)
    (ha : Solves (d.mean (P i)) (h i) (A i)) (hr : ClassicalField (d.mean (P i)) (baseR d D R (P i) (h i)))
    (hx : a i + r i • x ∈ d.Ω) :
    Lap (sample a r c (diffR d D R P A h) i) x =
      t i * (ratioField a h r t P A i x + ratioField a h r t P (seqR d D R P h) i x) *
        sample a r c (diffR d D R P A h) i x +
        c i*h i*t i^2 * resR d D R P h i (a i+r i • x) := by
  exact error_lap (A := A) (R := baseR d D R (P i)) (c := c) hd ht ha hr hx


end Corner.MeanZoom
