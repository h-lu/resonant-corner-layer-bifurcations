module
public import Resonant.TubeJets.Mask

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


lemma val_b_point (M : Cylinder) (h : ℝ) (p : Plane) :
    Band.bval M (Band.rescale h p) = valB M h p := by
  change M.b (h * p.1 * M.a p.2) p.2 = M.b (h * M.a p.2 * p.1) p.2
  rw [mul_right_comm]

lemma val_b (hm : Strip.Frame M) (R : Regime ι) :
    Controlled R (fun i => valB M (R.h i)) := by
  simpa only [val_b_point] using smooth (Band.b_smooth hm) R

lemma val_c (M : Cylinder) (h : ℝ) (p : Plane) :
    Band.cval M (Band.rescale h p) = valC M h p := by
  change M.c (h * p.1 * M.a p.2) p.2 = M.c (h * M.a p.2 * p.1) p.2
  rw [mul_right_comm]

lemma normal (hm : Strip.Frame M) (R : Regime ι) :
    Controlled R (fun i => fZ M (R.h i)) := by
  have he (i : ι) (p : Plane) : Band.zz M (Band.rescale (R.h i) p) = fZ M (R.h i) p := by
    rw [Band.zz,val_b_point]
    rfl
  simpa only [he] using smooth (Band.zz_smooth hm) R

lemma tangential (hm : Strip.Frame M) (R : Regime ι) :
    Controlled R (fun i => fX M (R.h i)) := by
  have he (i : ι) (p : Plane) :
      R.h i ^ 2 * Band.xx M (Band.rescale (R.h i) p) = fX M (R.h i) p := by
    rw [Band.xx,val_c]
    rw [val_b_point,← mul_pow,← mul_div_assoc,← mul_assoc]
    rfl
  simpa only [he] using ((Controlled.time R).pow 2).mul (smooth (Band.xx_smooth hm) R)

lemma log (hm : Strip.Frame M) (R : Regime ι) :
    Controlled R (fun i => logVal M (R.h i)) := by
  simp only [Band.log_eq]
  exact smooth (Band.log_smooth hm) R

lemma drift (hm : Strip.Frame M) (R : Regime ι) :
    Controlled R (fun _ => Strip.drift M) := by
  have he (i : ι) (p : Plane) :
      p.1 * Band.slope M (Band.rescale (R.h i) p) = Strip.drift M p :=
    (mul_div_assoc ..).symm
  simpa only [he] using (vertical R).mul (smooth (Band.slope_smooth hm) R)

lemma normal_row (hm : Strip.Frame M) (R : Regime ι) (I : Axis) :
    Controlled R (fun i p => dZ M (R.h i) p I) := by
  fin_cases I
  · exact ((log hm R).partial (1,0)).neg
  · exact Controlled.const R 1
  · exact Controlled.const R 0

lemma tangent_row (hm : Strip.Frame M) (R : Regime ι) (I : Axis) :
    Controlled R (fun i p => dX M (R.h i) p I) := by
  fin_cases I
  · exact (((log hm R).partial (0,1)).sub ((drift hm R).mul ((log hm R).partial (1,0)))).neg
  · exact (drift hm R).neg
  · exact Controlled.const R 1


end Corner.TubeJets
