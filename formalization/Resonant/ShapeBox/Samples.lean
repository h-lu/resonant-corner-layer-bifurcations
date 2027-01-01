module
public import Resonant.OperatorJets.Path
public import Resonant.ShapeTail.Value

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

abbrev Spot (p : ι → Plane) (l : ι) : ShapeCut.Box := (0,0,p l)
def shape (d : ι → ℝ) (l : ι) (u : ShapeCut.Box) := d l * Real.exp u.1
def time (R : Regime ι) (l : ι) (u : ShapeCut.Box) := R.h l * Real.exp u.2.1
def place (d : ι → ℝ) (R : Regime ι) (l : ι) (u : ShapeCut.Box) := (shape d l u,time R l u)
def axial (u : ShapeCut.Box) := u.2.2.1
def angle (u : ShapeCut.Box) := u.2.2.2

structure Sample (B : Block v P) (R : Regime ι) (d : ι → ℝ) (p : ι → Plane) : Prop where
  inner : ∀ᶠ l in R.l, d l ∈ interior B.K
  band : ∀ᶠ l in R.l, InBand (R.h l) (p l)
  turn : ∀ᶠ l in R.l, (p l).2 ∈ Icc 0 period

lemma place_spot (d : ι → ℝ) (R : Regime ι) (p : ι → Plane) (l : ι) :
    place d R l (Spot p l) = (d l,R.h l) := by simp [place,shape,time]

lemma cost_shape (B : Block v P) (hd : ∀ᶠ l in R.l, d l ∈ B.K) : Cost R false d := by
  obtain ⟨A,hA⟩ := B.compact.exists_bound_of_continuousOn continuousOn_id
  exact Cost.of_le (Rate.const R (abs_nonneg A)) (hd.mono fun l hl =>
    (hA _ hl).trans (le_abs_self _))

namespace Sample
variable (H : Sample B R d p)
include H

lemma inside : ∀ᶠ l in R.l, d l ∈ B.K := H.inner.mono fun _ h => interior_subset h

lemma shrink : Tendsto (fun l => R.h l * (p l).1) R.l (𝓝 0) := by
  apply squeeze_zero_norm' _ (Strip.shrink.comp R.down)
  filter_upwards [H.band,R.pos] with l hl hh
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left hl hh.le

lemma cost_z : Cost R false (fun l => (p l).1) := by
  apply Cost.of_le (Isolate.inv R)
  filter_upwards [H.shrink.eventually (Metric.ball_mem_nhds _ zero_lt_one),R.pos] with l ht hp
  rw [dist_zero_right,norm_mul,Real.norm_of_nonneg hp.le] at ht
  rw [Real.norm_of_nonneg (inv_pos.mpr hp).le,← one_div,le_div_iff₀' hp]
  exact ht.le

lemma cost_x : Cost R false (fun l => (p l).2) := by
  apply Cost.of_le (Rate.const R Meridian.positive.le)
  filter_upwards [H.turn] with l hl
  rw [Real.norm_of_nonneg hl.1]
  exact hl.2

lemma coords (n : ℕ) : Path R (Spot p) false n (fun _ q => q) :=
  identity ((Cost.const R (0:ℝ)).prod ((Cost.const R (0:ℝ)).prod (H.cost_z.prod H.cost_x))) n

lemma z_path (n : ℕ) : Path R (Spot p) false n (fun _ => axial) :=
  (((H.coords n).clm (ContinuousLinearMap.snd ℝ ℝ _)).clm
    (ContinuousLinearMap.snd ℝ ℝ _)).clm (ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma x_path (n : ℕ) : Path R (Spot p) false n (fun _ => angle) :=
  (((H.coords n).clm (ContinuousLinearMap.snd ℝ ℝ _)).clm
    (ContinuousLinearMap.snd ℝ ℝ _)).clm (ContinuousLinearMap.snd ℝ ℝ ℝ)

end Sample

end Corner.ShapeBox
