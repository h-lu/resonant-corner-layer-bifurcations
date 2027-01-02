module
public import Resonant.FibreShape.Separation
public import Resonant.ShapeBox.Samples
public import Resonant.ShapeBox.Paths
public import Resonant.ShapeBox.Metric
public import Resonant.ShapeBox.Geometry
public import Resonant.ShapeBox.Profile
public import Resonant.ShapeBox.Potential

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeBox.Samples
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

structure AxialSample (B : AxialBlock v P) (R : Regime ι) (d : ι → ℝ) (p : ι → Plane) : Prop where
  inner : ∀ᶠ l in R.l, d l ∈ interior B.K
  band : ∀ᶠ l in R.l, InBand (R.h l) (p l)
  turn : ∀ᶠ l in R.l, (p l).2 ∈ Icc 0 period

lemma axial_cost_shape (B : AxialBlock v P) (hd : ∀ᶠ l in R.l, d l ∈ B.K) : Cost R false d := by
  obtain ⟨A,hA⟩ := B.compact.exists_bound_of_continuousOn continuousOn_id
  exact Cost.of_le (Rate.const R (abs_nonneg A)) (hd.mono fun l hl =>
    (hA _ hl).trans (le_abs_self _))
namespace AxialSample
variable (H : AxialSample B R d p)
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
end AxialSample
end Corner.ShapeBox

-- Fibre-weighted version of Resonant.ShapeBox.Paths
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}
namespace AxialSample
variable (H : AxialSample B R d p)
include H

lemma shape_path (n : ℕ) : Path R (Spot p) false n (shape d) :=
  (Run.fixed (axial_cost_shape B H.inside)).mul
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
end AxialSample
end Corner.ShapeBox

-- Fibre-weighted version of Resonant.ShapeBox.Metric
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}
open ShapeAngle (base)
open ShapeKinetic (width radius volume)

lemma axial_tube (B : AxialBlock v P) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ ρ ∈ B.K, ∀ x, Valid P (ρ,x) t :=
  B.tube.mono fun _ hi ρ hr x => ⟨B.inside hr,(hi ρ hr x).1,(hi ρ hr x).2⟩
namespace Valid
variable (H : Valid P q t) (hf : TorusFamily P)
include H hf
end Valid
end Corner.ShapeBox

-- Fibre-weighted version of Resonant.ShapeBox.Geometry
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}
namespace AxialSample
variable (H : AxialSample B R d p)
include H

lemma metric (hu : ∀ q t, Valid P q t → TorusFamily P → Smooth U q t) (n : ℕ) :
    Path R (Spot p) false n (fun l u => slide U (place d R l u) u.2.2) :=
  H.slide_path U ((axial_tube B).mono fun _ ht ρ hr x => hu _ _ (ht ρ hr x) B.family) n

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
end AxialSample
end Corner.ShapeBox

-- Fibre-weighted version of Resonant.ShapeBox.Profile
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}
open ShapeTail

def axial_coefficient (B : AxialBlock v P) (d : ι → ℝ) (j : ℕ) (l : ι) (u : ShapeCut.Box) :=
  ShapeCut.rad P (B.profile j) (shape d l u,angle u) (axial u)
namespace AxialSample
variable (H : AxialSample B R d p)
include H

lemma profile_at (j n : ℕ) : Path R (Spot p) false n (axial_coefficient B d j) := by
  have hg : ShapeODE.Growing P.I (j+1:ℕ) (ShapeCut.rad P (B.profile j)) :=
    (ShapeCut.growth B.family (B.profiles.data j)).mono (by omega)
  let a (l : ι) := (d l,(p l).1,(p l).2)
  have hs : Path R a false n (fun _ => ShapeODE.joint (ShapeCut.rad P (B.profile j))) := by
    apply Run.of_iterated (H.inside.mono fun _ hr => hg.reorder (B.inside hr) _ _)
    intro k _
    obtain ⟨C,hC,hb⟩ := hg.estimate B.family.1 B.inside B.compact k
    have hh := grow ((Cost.const R 1).add (Isolate.norm_cost H.cost_z)) (j+1)
    apply Cost.of_le ((Cost.const R C).mul hh)
    filter_upwards [H.inside] with l hl
    exact (hb _ hl _ _).trans (le_abs_self _)
  have hu := (H.shape_path n).prod ((H.z_path n).prod (H.x_path n))
  refine chain (G := fun _ => ShapeODE.joint (ShapeCut.rad P (B.profile j))) ?_ hu
  simpa only [Spot,shape,axial,angle,Real.exp_zero,mul_one,a] using hs

lemma finite_path (m n : ℕ) :
    Path R (Spot p) false n (fun l => ShapeTail.finite P B.profile B.θ B.α (d l) (R.h l) m) := by
  unfold ShapeTail.finite
  apply OperatorJets.sum
  intro j hj
  apply (((H.time_path n).pow (j+1)).mul (H.profile_at (j+1) n)).congr
  filter_upwards [R.zero.eventually (eventually_eventually_nhds.mpr
    (cut_one B.choice.toChosen m))] with l hl
  have hh : Tendsto (time R l) (𝓝 (Spot p l)) (𝓝 (R.h l)) := by
    have ht : Continuous (time R l) := by unfold time; fun_prop
    simpa only [time,Spot,Real.exp_zero,mul_one] using ht.tendsto (Spot p l)
  filter_upwards [hh.eventually hl] with u hu
  unfold term sumTerm scaledTerm
  rw [show B.θ (R.h l*Real.exp u.2.1 / B.α j) = 1 from hu j hj,one_mul]
  rfl

lemma tail_path (n : ℕ) :
    Path R (Spot p) false n (fun l => tail P B.profile B.θ B.α (d l) (R.h l) n) := by
  have he := ((H.inside.and R.scale).and H.band).mono fun l hl =>
    ShapeTail.axial_estimate B.choice B.profiles B.family B.inside hl.1.1 hl.1.2
      (show |(p l).1| ≤ 8*Rlog (R.h l) from hl.2.trans (by
        unfold Rlog; linarith only [sq_nonneg (Real.log (1/R.h l))])) (p l).2 n
  exact Run.of_iterated (he.mono fun _ ht => ht.1) fun k hk =>
    Cost.of_le (Rate.power R (half n)) (he.mono fun _ hi => hi.2 k (hk.trans (Nat.le_succ n)))
end AxialSample
end Corner.ShapeBox

-- Fibre-weighted version of Resonant.ShapeBox.Potential
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : AxialBlock v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

lemma axial_lead_eq (B : AxialBlock v P) (hr : ρ ∈ P.I) (z x : ℝ) :
    v.lower z = (ShapeAngle.radius P ρ x)^2 * ShapeCut.rad P (B.profile 0) (ρ,x) z := by
  have hp := ShapeAngle.positive_radius B.family hr x
  rw [B.profiles.zero]
  change _ = _ * ShapeODE.lead v P (ρ,x) (ShapeAngle.radius P ρ x * z)
  rw [ShapeODE.leading_value,mul_div_cancel_left₀ z hp.ne',mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]
namespace AxialSample
variable (H : AxialSample B R d p)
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
  exact axial_lead_eq B hu _ _

lemma axial_potential (n : ℕ) : Path R (Spot p) false n
    (fun l u => ShapeKinetic.axial_potential B (place d R l u) u.2.2) :=
  (((H.metric (U := ShapeKinetic.width P) (fun _ _ h hf => h.breg hf) n).pow 2).mul
    (H.raw n)).sub ((Run.const R _ _ 2).mul (H.lower n))

lemma axial_change (i j : Axis) (n : ℕ) :
    Path R (Spot p) false n (fun l u => ShapeKinetic.axial_change B i j (place d R l u) u.2.2) := by
  have hf := H.metric (U := zz P) (fun _ _ h hf => h.zreg hf) n
  have hg := H.metric (U := xx P) (fun _ _ h hf => h.xreg hf) n
  exact ((((hf.mul (H.normal n i)).mul (H.normal n j)).sub
    (Run.const R _ _ (outer 1 Strip.normal i j))).add
      (((hg.mul (H.tangent n i)).mul (H.tangent n j)).sub
        ((((H.shape_path n).pow 2).mul (Run.const R _ _ (Strip.tangent i))).mul
          (Run.const R _ _ (Strip.tangent j))))).add
    (((H.axial_potential n).mul (Run.const R _ _ (val i))).mul (Run.const R _ _ (val j)))
end AxialSample
end Corner.ShapeBox
