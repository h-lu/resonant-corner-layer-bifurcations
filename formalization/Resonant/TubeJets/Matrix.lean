module
public import Resonant.TubeJets.Potential

@[expose] public noncomputable section
namespace Corner.TubeJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {P Q : Strip.Field} {p q : Plane}
  {ι : Type} {R : Regime ι} {u : ι → Plane} {F G : ι → Strip.Field} {I J : Axis}
  {h z x a b : ℝ} {n k : ℕ} {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U : Family 2}
variable {N : ℕ} {d : Data N} {D T : Set (Corner.E N)} {V : Family N}
  {g : JetPull.Angles → Corner.E N} {w : ι → JetPull.Slot}


lemma outer {U : ι → Plane → Row} (hf : Controlled R F)
    (hu : ∀ I, Controlled R (fun i p => U i p I)) (I J : Axis) :
    Controlled R (fun i p => Strip.outer (F i p) (U i p) I J) :=
  (hf.mul (hu I)).mul (hu J)

lemma flat (S : Scale) (M : Cylinder) (R : Regime ι) (I J : Axis) :
    Controlled R (fun i p => Strip.flat S M (R.h i) p I J) := by
  have ht := ((Controlled.time R).mul (Controlled.const R M.ρ)).pow 2
  exact ((outer (U := fun _ _ => Strip.normal) (Controlled.const R 1)
    (fun _ => Controlled.const R _) I J).add
    (outer (U := fun _ _ => tangent) ht (fun _ => Controlled.const R _) I J)).add
    (outer (U := fun _ _ => val) (linear S R) (fun _ => Controlled.const R _) I J)

lemma curved (hm : Strip.Frame M) (hp : Controlled R (fun i => pot M (R.h i))) (I J : Axis) :
    Controlled R (fun i p => Strip.curved M (R.h i) p I J) := by
  have ht := ((val_b hm R).pow 2).mul hp
  exact ((outer (U := fun i => dZ M (R.h i)) (normal hm R) (normal_row hm R) I J).add
    (outer (U := fun i => dX M (R.h i)) (tangential hm R) (tangent_row hm R) I J)).add
    (outer (U := fun _ _ => val) ht (fun _ => Controlled.const R _) I J)

lemma coefficients (hm : ModelSmooth M) (hp : Controlled R (fun i => pot M (R.h i))) (S : Scale) :
    GraphBounds.Coefficients R S M := by
  have hf := frame hm
  intro I J
  exact symbol ((cutoff hf R).mul ((curved hf hp I J).sub (flat S M R I J)))
    ((R.down.eventually (valid hm)).mono fun i hi => hi.corrected S I J)

theorem plane_coefficients (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (R : Regime ι) (S : Scale) :
    GraphBounds.Coefficients R S M :=
  coefficients hm.1 (plane hv hd hD hm R) S


end Corner.TubeJets
