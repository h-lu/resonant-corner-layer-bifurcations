module
public import Resonant.ShapeZone.Bounds

@[expose] public noncomputable section
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (Ready)
variable {B : Block v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}

def mid (v : Normal) (n m : ℕ) (p : Plane) : ℝ :=
  PairResolvent.center v p.1 p.2 n m
def rad (A : ℝ) (p : Plane) : ℝ := width A p.2

def centers (v : Normal) (d : ι → ℝ) (R : Regime ι) (N M : ι → ℕ) (i : ι) (y : Hub) :=
  mid v (N i) (M i) (shift d R i y)
def radii (A : ℝ) (d : ι → ℝ) (R : Regime ι) (i : ι) (y : Hub) :=
  rad A (shift d R i y)

lemma mid_smooth (v : Normal) (n m : ℕ) : ContDiff ℝ ∞ (mid v n m) :=
  (contDiff_const.add (((contDiff_snd.mul contDiff_fst).mul contDiff_const).pow 2)).add
    ((contDiff_snd.mul contDiff_const).pow 2)

lemma rad_smooth (A : ℝ) : ContDiff ℝ ∞ (rad A) :=
  contDiff_const.mul (contDiff_snd.pow 2)

lemma centers_smooth (v : Normal) (d : ι → ℝ) (R : Regime ι) (N M : ι → ℕ) (i : ι) :
    ContDiff ℝ ∞ (centers v d R N M i) :=
  (mid_smooth ..).comp (ShapeBox.shift_smooth d R i)

lemma radii_smooth (A : ℝ) (d : ι → ℝ) (R : Regime ι) (i : ι) :
    ContDiff ℝ ∞ (radii A d R i) :=
  (rad_smooth A).comp (ShapeBox.shift_smooth d R i)

namespace Zone
variable (Z : Zone v K γ d R N M) (H : Ready B K S γ C ε)
include Z H

lemma centers_path (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (centers v d R N M) := by
  have hf := (ShapeBox.data (Z.inside H)).scale n
  have hh := hf.clm (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hr := hf.clm (ContinuousLinearMap.fst ℝ ℝ ℝ)
  exact ((Run.const R _ n (-v.a)).add (((hh.mul hr).mul (Run.fixed (Z.cost_n H))).pow 2)).add
    ((hh.mul (Run.fixed Z.cost_m)).pow 2)

lemma radii_path (A : ℝ) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (radii A d R) := by
  have hf := (ShapeBox.data (Z.inside H)).scale n
  exact (Run.const R _ n (A+1)).mul ((hf.clm (ContinuousLinearMap.snd ℝ ℝ ℝ)).pow 2)

lemma guard :
    ContourJets.Guard R (fun _ => (0:Hub)) (moved B S d R M) (centers v d R N M)
      (radii (coefficient S γ C) d R) := by
  refine ContourJets.guard (Z.centers_path H 0) (Z.radii_path H _ 0)
    (Z.coercivity H) (Isolate.inv_sq R) ?_
  filter_upwards [Z.point H,Z.space H (coefficient S γ C),Z.bound] with i hi hs hb θ
  rw [ShapeBox.moved_zero hi.valid,centers,radii,shift_zero]
  exact PairResolvent.safe hi hs hb θ

end Zone

end Corner.ShapeZone
