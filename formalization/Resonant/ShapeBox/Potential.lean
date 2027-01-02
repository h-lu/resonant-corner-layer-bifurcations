module
public import Resonant.ShapeBox.Profile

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

lemma lead_eq (B : Block v P) (hr : ρ ∈ P.I) (z x : ℝ) :
    v.lower z = (ShapeAngle.radius P ρ x)^2 * ShapeCut.rad P (B.profile 0) (ρ,x) z := by
  have hp := ShapeAngle.positive_radius B.family hr x
  rw [B.profiles.zero]
  change _ = _ * ShapeODE.lead v P (ρ,x) (ShapeAngle.radius P ρ x * z)
  rw [ShapeODE.leading_value,mul_div_cancel_left₀ z hp.ne',mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]

namespace Sample
variable (H : Sample B R d p)
include H

lemma full (n : ℕ) :
    Path R (Spot p) false n (fun l u =>
      ShapeSum.full P B.profile B.θ B.α (ShapeTail.logBox (d l) (R.h l) u)) := by
  apply ((H.tail_path n).add (H.finite_path n n)).congr
  filter_upwards with l
  filter_upwards with u
  rw [ShapeTail.tail,sub_add_cancel]

lemma raw (n : ℕ) : Path R (Spot p) false n (fun l u =>
    pot (B.Y (shape d l u)) (time R l u) u.2.2) :=
  (Run.const R _ _ 2).mul ((H.profile_at 0 n).add (H.full n))

lemma lower (n : ℕ) : Path R (Spot p) false n (fun _ u => v.lower (axial u)) := by
  have ha := H.metric (U := ShapeKinetic.radius P) (fun _ _ h hf => h.rad hf) n
  apply ((ha.pow 2).mul (H.profile_at 0 n)).congr
  filter_upwards [H.inside] with l hl
  have ht : Tendsto (shape d l) (𝓝 (Spot p l)) (𝓝 (d l)) := by
    have hh : Continuous (shape d l) := by unfold shape; fun_prop
    simpa [shape] using hh.tendsto (Spot p l)
  filter_upwards [ht.eventually (B.family.1.eventually_mem (B.inside hl))] with u hu
  exact lead_eq B hu _ _

lemma potential (n : ℕ) : Path R (Spot p) false n
    (fun l u => ShapeKinetic.potential B (place d R l u) u.2.2) :=
  (((H.metric (U := ShapeKinetic.width P) (fun _ _ h hf => h.breg hf) n).pow 2).mul
    (H.raw n)).sub ((Run.const R _ _ 2).mul (H.lower n))

lemma change (i j : Axis) (n : ℕ) :
    Path R (Spot p) false n (fun l u => ShapeKinetic.change B i j (place d R l u) u.2.2) := by
  have hf := H.metric (U := zz P) (fun _ _ h hf => h.zreg hf) n
  have hg := H.metric (U := xx P) (fun _ _ h hf => h.xreg hf) n
  exact ((((hf.mul (H.normal n i)).mul (H.normal n j)).sub
    (Run.const R _ _ (outer 1 Strip.normal i j))).add
      (((hg.mul (H.tangent n i)).mul (H.tangent n j)).sub
        ((((H.shape_path n).pow 2).mul (Run.const R _ _ (Strip.tangent i))).mul
          (Run.const R _ _ (Strip.tangent j))))).add
    (((H.potential n).mul (Run.const R _ _ (val i))).mul (Run.const R _ _ (val j)))

end Sample

end Corner.ShapeBox
