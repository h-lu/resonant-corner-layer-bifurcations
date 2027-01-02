module
public import Resonant.ShapeBox.Samples

@[expose] public noncomputable section
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : Block v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

lemma exponential {F : ι → ShapeCut.Box → ℝ}
    (hf : Path R (Spot p) false n F) (he : ∀ l, F l (Spot p l) = 0) :
    Path R (Spot p) false n (fun i u => Real.exp (F i u)) :=
  chain (compact (isCompact_singleton (x := (0:ℝ)))
    (f := Real.exp) (fun _ _ => Real.contDiff_exp.contDiffAt)
    (Eventually.of_forall he) n) hf

namespace Sample
variable (H : Sample B R d p)
include H

lemma shape_path (n : ℕ) : Path R (Spot p) false n (shape d) :=
  (Run.fixed (cost_shape B H.inside)).mul
    (exponential ((H.coords n).clm (ContinuousLinearMap.fst ℝ ℝ _)) (fun _ => rfl))

lemma instant (n : ℕ) : Path R (Spot p) false n (fun _ u => u.2.1) :=
  ((H.coords n).clm (ContinuousLinearMap.snd ℝ ℝ _)).clm (ContinuousLinearMap.fst ℝ ℝ _)

lemma time_path (n : ℕ) : Path R (Spot p) false n (time R) :=
  (Run.fixed (Cost.h R)).mul (exponential (H.instant n) (fun _ => rfl))

lemma place_path (n : ℕ) : Path R (Spot p) false n (place d R) :=
  (H.shape_path n).prod (H.time_path n)

lemma chart_path (n : ℕ) : Path R (Spot p) false n
    (fun l u => ((shape d l u,angle u),time R l u * axial u)) :=
  ((H.shape_path n).prod (H.x_path n)).prod ((H.time_path n).mul (H.z_path n))

lemma slide_path (G : Plane → ℝ → ℝ)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ ρ ∈ B.K, ∀ x,
      ContDiffAt ℝ ∞ (Function.uncurry G) ((ρ,x),t)) (n : ℕ) :
    Path R (Spot p) false n (fun l u => slide G (place d R l u) u.2.2) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  have hc := (B.compact.prod (isCompact_Icc (a := 0) (b := period))).prod
    (isCompact_closedBall (0:ℝ) r)
  refine chain (G := fun _ => Function.uncurry G) ?_ (H.chart_path n)
  apply compact (f := Function.uncurry G) hc
  · exact fun y hy => hb hy.2 _ hy.1.1 _
  filter_upwards [H.inside,H.turn,H.shrink.eventually (closedBall_mem_nhds _ hr)] with l hl ht hz
  simpa only [Spot,shape,time,axial,angle,Real.exp_zero,mul_one] using
    (show ((d l,(p l).2),R.h l*(p l).1) ∈ (B.K ×ˢ Icc 0 period) ×ˢ closedBall 0 r from
      ⟨⟨hl,ht⟩,hz⟩)

end Sample

end Corner.ShapeBox
