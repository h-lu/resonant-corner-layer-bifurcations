module
public import Resonant.ShapeBox.Metric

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

lemma Smooth.up (hs : Smooth U q t) : Smooth (ShapeSlide.up U) q t := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry fun y : Plane × ℝ => U y.1) ((q,t),t) :=
    hs.comp (f := fun y : (Plane × ℝ) × ℝ => (y.1.1,y.2)) ((q,t),t)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hh.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

lemma Smooth.diff (hs : Smooth U q t) : Smooth (ShapeMetric.diff U) q t := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry fun y : Plane × ℝ => fun s => U (y.1.1,s) y.2)
      ((q,t),q.2) :=
    hs.comp (f := fun y : (Plane × ℝ) × ℝ => ((y.1.1.1,y.2),y.1.2)) ((q,t),q.2)
      ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)
  exact (hh.fderiv (g := fun y : Plane × ℝ => y.1.2) (m := ∞) contDiffAt_fst.snd
    (by simp)).clm_apply contDiffAt_const

lemma Valid.logX_smooth (H : Valid P q t) (hf : TorusFamily P) :
    Smooth (logX P) q t :=
  (H.log hf).diff.sub ((contDiffAt_snd.mul (H.twist_reg hf)).mul (H.log hf).up)

namespace Sample
variable (H : Sample B R d p)
include H

lemma metric (hu : ∀ q t, Valid P q t → TorusFamily P → Smooth U q t) (n : ℕ) :
    Path R (Spot p) false n (fun l u => slide U (place d R l u) u.2.2) :=
  H.slide_path U ((tube B).mono fun _ ht ρ hr x => hu _ _ (ht ρ hr x) B.family) n

lemma normal (n : ℕ) (i : Axis) :
    Path R (Spot p) false n (fun l u => normalRow P (place d R l u) u.2.2 i) := by
  fin_cases i
  · exact ((H.time_path n).mul (H.metric (U := logZ P)
      (fun _ _ h hf => (h.log hf).up) n)).neg
  · exact Run.const R _ _ 1
  exact Run.const R _ _ 0

lemma tangent (n : ℕ) (i : Axis) :
    Path R (Spot p) false n (fun l u => tangentRow P (place d R l u) u.2.2 i) := by
  fin_cases i
  · exact ((H.time_path n).mul (H.metric (U := logX P)
      (fun _ _ h hf => h.logX_smooth hf) n)).neg
  · exact (((H.time_path n).mul (H.z_path n)).mul (H.metric (U := twist P)
      (fun _ _ h hf => h.twist_reg hf) n)).neg
  exact Run.const R _ _ 1

end Sample

end Corner.ShapeBox
