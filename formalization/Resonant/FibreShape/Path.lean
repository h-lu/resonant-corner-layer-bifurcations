module
public import Resonant.FibreShape.Count
public import Resonant.PolePath.Difference
public import Resonant.PolePath.Basics
public import Resonant.PolePath.Relative
public import Resonant.PolePath.Scale
public import Resonant.PolePath.Rectangle
public import Resonant.PolePath.Window

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PolePath.Difference
namespace Corner.PolePath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble AxialPoint AxialLocal)
variable {X₁ X₂ : ι → ℝ}

lemma axial_identity (H₀ : AxialDouble G K x R N D s σ Y T) :
    ∃ C > 0, ∀ᶠ i in R.l,
      |(T i^2)⁻¹ - (R.h i^2)⁻¹ - (Y i^2-x^2)*(N i:ℝ)^2/v.a| ≤ |Y i-x| * C := by
  obtain ⟨ε,C,j,H,h⟩ := H₀.graph
  obtain ⟨_,a,b,_,rfl⟩ := H.interval
  have ha : 0 < a := by
    have ht := G.torus (interior_subset (H.inside (left_mem_Icc.mpr (H₀.mem.1.trans H₀.mem.2))))
    rw [← ht.2.2.1]
    exact ht.1.1
  have hc := H.bound
  refine ⟨2*C/a,by positivity,?_⟩
  filter_upwards [h,H₀.track.large.pos] with i hi hn
  obtain ⟨hj,hx,hy⟩ := hi
  obtain ⟨f,hf⟩ := H.roots _ _ hj (by exact_mod_cast hn)
  have he := graph ha G.cal.a_pos hc hf hx.mem hy.mem
  rw [inverse,(hf.2.1 _ hy.mem).2.2.2 _ hy.small hy.center.2.2 |>.symm,
    inverse,(hf.2.1 _ hx.mem).2.2.2 _ hx.small hx.center.2.2 |>.symm] at he
  exact he
end Corner.PolePath

-- Fibre-weighted version of Resonant.PolePath.Basics
namespace Corner.PolePath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble AxialPoint AxialLocal)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
include H₀

lemma axial_inside : K ⊆ interior G.K := by
  obtain ⟨_,_,_,hl,_⟩ := H₀.graph
  exact hl.inside

lemma axial_interval : ShapeInterval P.I K := by
  obtain ⟨_,_,_,hl,_⟩ := H₀.graph
  exact hl.interval

lemma axial_xpos : 0 < x := by
  have ht := G.torus (interior_subset (axial_inside H₀ H₀.mem))
  rw [← ht.2.2.1]
  exact ht.1.1

lemma axial_points : ∀ᶠ i in R.l, Y i ∈ K ∧ 0 < T i ∧
    Quartic.Allowed v (G.Y (Y i)) (T i) (D i) ∧
    rapidWave (ShapeFrame.axial_waves G (Y i) (T i) (N i) (D i)) := by
  obtain ⟨_,_,_,_,he⟩ := H₀.graph
  filter_upwards [he] with i hi
  exact ⟨hi.2.2.mem,hi.2.2.small.1,hi.2.2.allowed,hi.2.2.rapid⟩

lemma axial_apart : ∀ᶠ i in R.l, Y i-x ≠ 0 := by
  obtain ⟨A,_,h⟩ := H₀.dist
  filter_upwards [R.pos,h] with i hp he hh
  have ht := he.1
  rw [hh,abs_zero,mul_zero] at ht
  exact (pow_pos hp _).not_ge ht

lemma axial_nearby : Tendsto (fun i => Y i-x) R.l (𝓝 0) := by
  obtain ⟨A,_,h⟩ := H₀.dist
  have ht := (R.zero.pow 5).const_mul A
  rw [zero_pow (by decide),mul_zero] at ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun _ => abs_nonneg _) (h.mono fun _ hi => hi.2))

lemma axial_near : Tendsto Y R.l (𝓝 x) := by
  simpa only [sub_add_cancel,zero_add] using (axial_nearby H₀).add_const x

lemma axial_horizontal :
    Tendsto (fun i => (R.h i*x*N i)^2) R.l (𝓝 (v.a*s)) := by
  have hh := (G.torus (interior_subset (axial_inside H₀ H₀.mem))).2.2.1
  simpa only [meridianK,hh] using H₀.track.first

lemma axial_vertical :
    Tendsto (fun i => (R.h i*D i)^2) R.l (𝓝 (v.a*(1-s))) := H₀.track.second
end Corner.PolePath

-- Fibre-weighted version of Resonant.PolePath.Relative
namespace Corner.PolePath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
include H₀

lemma axial_slope_limit : Tendsto (fun i => slope x (Y i) (R.h i) (T i)) R.l (𝓝 (2*s/x)) := by
  have hx := axial_xpos H₀
  have hv := G.cal.a_pos
  obtain ⟨C,hC,h⟩ := axial_identity H₀
  have ht := (((axial_near H₀).add_const x).mul (axial_horizontal H₀)).div_const (x^2*v.a)
  rw [show (x+x)*(v.a*s)/(x^2*v.a) = 2*s/x by field_simp; ring] at ht
  have hz := (R.zero.pow 2).mul_const C
  rw [zero_pow (by decide),zero_mul] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.sub hz :
    Tendsto (fun i => (Y i+x)*(R.h i*x*N i)^2/(x^2*v.a) - R.h i^2*C) R.l (𝓝 (2*s/x)))
    (by simpa using ht.add hz :
    Tendsto (fun i => (Y i+x)*(R.h i*x*N i)^2/(x^2*v.a) + R.h i^2*C) R.l (𝓝 (2*s/x))) ?_ ?_
  all_goals
    filter_upwards [h,axial_apart H₀] with i he hi
    linarith only [abs_le.mp (slope_error hx hi hv he)]

lemma axial_dilation_limit : Tendsto (fun i => dilation (R.h i) (T i)) R.l (𝓝 1) := by
  have ht := (((axial_slope_limit H₀).mul (axial_nearby H₀)).add_const 1)
  rw [mul_zero,zero_add] at ht
  have he := ht.inv₀ one_ne_zero
  rw [inv_one] at he
  refine he.congr' ?_
  filter_upwards [axial_apart H₀,R.pos,axial_points H₀] with i hi hh hy
  have hp := hy.2.1
  unfold slope dilation
  rw [div_mul_cancel₀ _ hi]
  field_simp
  ring

lemma axial_rate_limit : Tendsto (fun i => rate x (Y i) (R.h i) (T i)) R.l (𝓝 (-2*s/x)) := by
  have ht := ((axial_slope_limit H₀).mul (axial_dilation_limit H₀)).neg
  rw [mul_one,← neg_div,← neg_mul] at ht
  refine ht.congr' ?_
  filter_upwards [R.pos,axial_points H₀] with i hh hy
  have hp := hy.2.1
  unfold rate slope dilation
  field_simp
  ring

lemma axial_ratio_limit : Tendsto (fun i => T i / R.h i) R.l (𝓝 1) := by
  have ht := (axial_dilation_limit H₀).sqrt
  rw [Real.sqrt_one] at ht
  refine ht.congr' ?_
  filter_upwards [R.pos,axial_points H₀] with i hh hy
  rw [dilation,← div_pow,Real.sqrt_sq (div_nonneg hy.2.1.le hh.le)]

lemma axial_time_zero : Tendsto T R.l (𝓝[>] 0) := by
  have ht := (axial_ratio_limit H₀).mul R.zero
  rw [mul_zero] at ht
  exact tendsto_nhdsWithin_iff.mpr
    ⟨ht.congr' (R.pos.mono fun _ hi => div_mul_cancel₀ _ hi.ne'),
      (axial_points H₀).mono fun _ hi => hi.2.1⟩

lemma axial_horizontal_limit :
    Tendsto (fun i => rate x (Y i) (R.h i*x) (T i*Y i)) R.l (𝓝 (2*(1-s)/x)) := by
  have hx := axial_xpos H₀
  have ht := (((axial_rate_limit H₀).mul ((axial_near H₀).pow 2)).add ((axial_near H₀).add_const x)).div_const (x^2)
  rw [show (-2*s/x*x^2+(x+x))/x^2 = 2*(1-s)/x by field_simp; ring] at ht
  refine ht.congr' ?_
  filter_upwards [R.pos,axial_apart H₀] with i hh he
  unfold rate dilation
  field_simp
  ring

lemma axial_vertical_limit {D₀ : ι → ℕ} (ht : Tendsto (fun i => (R.h i*D₀ i)^2) R.l (𝓝 a)) :
    Tendsto (fun i => ((T i*D₀ i)^2-(R.h i*D₀ i)^2)/(Y i-x)) R.l (𝓝 (-2*s/x*a)) := by
  refine ((axial_rate_limit H₀).mul ht).congr' ?_
  filter_upwards [R.pos,axial_apart H₀] with i hh he
  unfold rate dilation
  field_simp
end Corner.PolePath

-- Fibre-weighted version of Resonant.PolePath.Scale
namespace Corner.PolePath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
include H₀

lemma axial_difference : ∃ C > 0, ∀ᶠ i in R.l, |T i-R.h i| ≤ C * |Y i-x| * R.h i := by
  obtain ⟨C,hC,ht⟩ := bounded (axial_rate_limit H₀)
  refine ⟨C,hC,?_⟩
  filter_upwards [R.pos,axial_points H₀,axial_apart H₀,ht] with i hh hi he hu
  exact height hi.2.1 hh he hu

lemma axial_inside_height : ∀ᶠ i in R.l, ∀ h ∈ uIcc (R.h i) (T i),
    R.h i/2 ≤ h ∧ h ≤ 2*R.h i := by
  filter_upwards [R.pos,(axial_ratio_limit H₀).eventually (Icc_mem_nhds
    (by norm_num : (1:ℝ)/2 < 1) one_lt_two)] with i hi he h hh
  have h₁ := (le_div_iff₀ hi).mp he.1
  have h₂ := (div_le_iff₀ hi).mp he.2
  exact ⟨le_trans (le_min (by linarith) (by linarith)) hh.1,
    hh.2.trans (max_le (by linarith) h₂)⟩

lemma axial_stage : ∀ᶠ i in R.l, uIcc x (Y i) ⊆ K := by
  have hi := axial_interval H₀
  obtain ⟨_,a,b,_,rfl⟩ := hi
  filter_upwards [axial_points H₀] with i hi
  exact Icc_subset_Icc (le_min H₀.mem.1 hi.1.1) (max_le H₀.mem.2 hi.1.2)
end Corner.PolePath

-- Fibre-weighted version of Resonant.PolePath.Rectangle
namespace Corner.PolePath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
include H₀

lemma axial_shape (h : Within R x Y T X₁ X₂) : Tendsto X₁ R.l (𝓝 x) :=
  between tendsto_const_nhds (axial_near H₀) (Eventually.of_forall fun i => (h i).1)

lemma axial_scale (h : Within R x Y T X₁ X₂) : Tendsto (fun i => X₂ i/R.h i) R.l (𝓝 1) := by
  refine between tendsto_const_nhds (axial_ratio_limit H₀) ?_
  filter_upwards [R.pos] with i hi
  have he := (h i).2
  rw [mem_uIcc] at he ⊢
  rcases he with he|he
  · exact .inl ⟨(one_le_div hi).mpr he.1,div_le_div_of_nonneg_right he.2 hi.le⟩
  exact .inr ⟨div_le_div_of_nonneg_right he.1 hi.le,(div_le_one hi).mpr he.2⟩

lemma axial_time (h : Within R x Y T X₁ X₂) : Tendsto X₂ R.l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨between R.zero
    ((axial_time_zero H₀).mono_right nhdsWithin_le_nhds)
    (Eventually.of_forall fun i => (h i).2),?_⟩
  filter_upwards [R.pos,axial_inside_height H₀] with i hi hh
  exact (half_pos hi).trans_le (hh _ (h i).2).1

lemma axial_frequency (h : Within R x Y T X₁ X₂) :
    Tendsto (fun i => X₂ i*X₁ i*N i) R.l (𝓝 (Real.sqrt (v.a*s))) := by
  have hx := axial_xpos H₀
  have ht := (((axial_scale H₀ h).mul ((axial_shape H₀ h).div_const x)).mul (axial_horizontal H₀).sqrt)
  rw [div_self hx.ne',one_mul,one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [R.pos] with i hi
  rw [Real.sqrt_sq (by positivity)]
  field_simp
end Corner.PolePath

-- Fibre-weighted version of Resonant.PolePath.Window
namespace Corner.PolePath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
include H₀

lemma axial_freq_pos : 0 < Real.sqrt (v.a*s) := by
  apply Real.sqrt_pos.mpr
  exact mul_pos G.cal.a_pos (by rcases H₀.pole with rfl|rfl <;> norm_num)

lemma axial_level (h : Within R x Y T X₁ X₂) :
    Tendsto (fun i => ShapeGraph.mainTerm v.a (N i) (D i) (X₁ i) (X₂ i)) R.l (𝓝 0) := by
  have ht := (axial_scale H₀ h).pow 2
  rw [one_pow] at ht
  have hu := ((axial_frequency H₀ h).pow 2).add (ht.mul (axial_vertical H₀))
  rw [Real.sq_sqrt (mul_nonneg G.cal.a_pos.le H₀.track.interval.1),
      show v.a*s + 1*(v.a*(1-s)) = v.a by ring] at hu
  have hv := hu.sub_const v.a
  rw [sub_self] at hv
  refine hv.congr' ?_
  filter_upwards [R.pos] with i hi
  unfold ShapeGraph.mainTerm
  rw [← mul_pow (X₂ i / R.h i),← mul_assoc,div_mul_cancel₀ _ hi.ne']

lemma axial_high (h : Within R x Y T X₁ X₂) :
    ∀ᶠ i in R.l, High (X₂ i) (N i) := by
  have ht := axial_time H₀ h
  let R' : Regime ι := ⟨R.l,X₂,ht⟩
  have hz := R'.rpow (show 0 < 1 + (-1/3:ℝ) by norm_num)
  have he := (axial_frequency H₀ h).div (axial_shape H₀ h) (axial_xpos H₀).ne'
  filter_upwards [hz.eventually_lt he (div_pos (axial_freq_pos H₀) (axial_xpos H₀)),R'.pos,
    (axial_shape H₀ h).eventually (lt_mem_nhds (axial_xpos H₀))] with i hi hj hk
  change 0 < X₂ i at hj
  change 0 < X₁ i at hk
  change X₂ i ^ (1+(-1/3:ℝ)) < X₂ i * X₁ i * N i / X₁ i at hi
  rw [Real.rpow_add hj,Real.rpow_one,mul_right_comm (X₂ i) (X₁ i),mul_div_cancel_right₀ _
    hk.ne'] at hi
  exact (lt_of_mul_lt_mul_left hi hj.le).le

lemma axial_window (hc : 0 < c) :
    ∀ᶠ i in R.l, ∀ z ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i),
      z ∈ K ∧ 0 < h ∧ NearEnergy v (G.Y z) (G.levels z) c h (N i) (D i) ∧
        High h (N i) ∧ h / meridianK (G.Y z) h (N i) ≤ 1 := by
  apply every
  intro X₁ X₂ h
  have ht := axial_time H₀ h
  have hl := (axial_level H₀ h).abs
  rw [abs_zero] at hl
  filter_upwards [axial_stage H₀,axial_high H₀ h,hl.eventually (Iic_mem_nhds hc),
    ht.eventually eventually_mem_nhdsWithin,
    (ht.mono_right nhdsWithin_le_nhds).eventually_lt (axial_frequency H₀ h) (axial_freq_pos H₀)]
    with i hi hn he hh hp
  have hz := hi (h i).1
  have hk := interior_subset (axial_inside H₀ hz)
  have hG := G.torus hk
  refine ⟨hz,hh,⟨.inl hG.2.1,.inl ?_⟩,hn,?_⟩
  · rw [ShapeGraph.comparison (G.beta hk) hG.2.2.1]
    exact he
  rw [meridianK,hG.2.2.1]
  exact (div_le_one (lt_trans hh hp)).mpr hp.le
end Corner.PolePath
