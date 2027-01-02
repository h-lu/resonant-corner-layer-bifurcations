module
public import Resonant.FibreShape.Frame
public import Resonant.ShapeZone.Zone
public import Resonant.ShapeZone.Bounds
public import Resonant.ShapeZone.Guard
public import Resonant.ShapeZone.Project
public import Resonant.ShapeZone.Gram
public import Resonant.ShapeZone.Flight
public import Resonant.ShapeZone.Core
public import Resonant.ShapeZone.Recenter

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeZone.Zone
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (AxialReady)
variable {B : AxialBlock v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
namespace Zone
variable (Z : Zone v K γ d R N M) (H : AxialReady B K S γ C ε)
include Z H

lemma axial_inside : ∀ᶠ i in R.l, d i ∈ interior B.K := Z.shape.mono fun _ hi => H.inside hi

lemma axial_pos : ∀ᶠ i in R.l, 0 < d i :=
  (Z.axial_inside H).mono fun _ hi => (B.smooth (B.inside (interior_subset hi))).1

lemma axial_point : ∀ᶠ i in R.l, ShapeSpeed.AxialControl B S (d i,R.h i) γ C C :=
  (Z.shape.and (R.down.eventually (Ioo_mem_nhdsGT H.interval.positive))).mono fun _ hi =>
    H.point _ hi.1 _ hi.2

lemma axial_box : ∀ᶠ i in R.l, (d i,R.h i) ∈ B.box ε :=
  (Z.axial_inside H).and (R.down.eventually (Ioo_mem_nhdsGT H.interval.positive))

lemma axial_space (A : ℝ) : ∀ᶠ i in R.l, Space (d i) (R.h i) γ A (N i) := by
  obtain ⟨D,hD,hb⟩ := SmallBand.axial_uniform_inverse B
  have ht : Tendsto (fun i => 2*width A (R.h i)) R.l (𝓝 0) := by
    simpa [width] using (((R.zero.pow 2).const_mul (A+1)).const_mul 2)
  filter_upwards [Z.grows.eventually (eventually_gt_atTop (D^2*|4*(A+1)|)),Z.axial_inside H,Z.axial_pos H,
    ht.eventually (gt_mem_nhds (div_pos H.ground.pos (by norm_num : (0:ℝ) < 8)))]
    with i hn hr hp hs
  refine ⟨?_,hs⟩
  rw [← div_lt_iff₀' (sq_pos_of_pos hp),div_eq_inv_mul,← inv_pow]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (hb _ (interior_subset hr)) 2) (abs_nonneg _))) hn

lemma axial_rim : ∀ᶠ i in R.l, Rim (B.levels (d i)) (R.h i) (N i) (M i)
    (PairResolvent.center v (d i) (R.h i) (N i) (M i)) (width (coefficient S γ C) (R.h i)) := by
  filter_upwards [Z.axial_point H,Z.axial_space H (coefficient S γ C),Z.bound] with i hi hs hb
  exact (ShapePair.axial_margin hi hs (m := M i) hb).rim hi.valid.hp
    (width_pos hi.coefficient_pos hi.valid.hp)

lemma axial_pair : ∀ᶠ i in R.l, PairFrame v (B.Y (d i)) (B.levels (d i)) (R.h i) (N i) (M i)
    (ShapeFrame.axial_waves B (d i) (R.h i) (N i) (M i)) ∧
    Compass.Oriented (ShapeFrame.seed v (N i)) (ShapeFrame.axial_waves B (d i) (R.h i) (N i) (M i)) := by
  filter_upwards [Z.axial_point H,Z.axial_rim H,Z.nonzero] with i hi hr hn
  exact ShapeFrame.choice B.cal hr hn H.ground.potential hi.valid (fun k => hi.ordered k _)
end Zone
end Corner.ShapeZone

-- Fibre-weighted version of Resonant.ShapeZone.Bounds
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (AxialReady)
variable {B : AxialBlock v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
namespace Zone
variable (Z : Zone v K γ d R N M) (H : AxialReady B K S γ C ε)
include Z H

lemma axial_inv : Cost R false (fun i => (d i)⁻¹) := by
  obtain ⟨D,hD,hb⟩ := SmallBand.axial_uniform_inverse B
  apply Cost.of_le (Rate.const R hD.le)
  filter_upwards [Z.axial_inside H,Z.axial_pos H] with i hi hp
  rw [Real.norm_of_nonneg (by positivity)]
  exact hb _ (interior_subset hi)

lemma axial_k_pos : ∀ᶠ i in R.l, 0 < momentum (d i) (R.h i) (N i) := by
  filter_upwards [Z.axial_pos H,R.pos,Z.nonzero] with i hp hh hn
  unfold momentum; positivity

lemma axial_cost_n : Cost R false (fun i => (N i:ℝ)) := by
  apply Cost.of_le (((Isolate.inv R).mul (Z.axial_inv H)).mul (Cost.const R (ceiling v γ)))
  filter_upwards [Z.k_le,Z.axial_pos H,R.pos] with i hi hp hh
  rw [Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [← mul_inv,← div_eq_inv_mul,le_div_iff₀' (by positivity)]
  exact hi

lemma axial_coercivity : Cost R false (fun i => (coercive (d i) (R.h i))⁻¹) := by
  have ha := ShapeBox.grow ((Isolate.inv R).mul (Z.axial_inv H)) 2
  apply Cost.of_le ((Cost.const R (2:ℝ)).mul ((Cost.const R (1:ℝ)).add ha))
  filter_upwards [Z.axial_pos H,R.pos] with i hp hh
  rw [Real.norm_of_nonneg (inv_pos.mpr (PairResolvent.coercive_pos hp hh)).le,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [PairResolvent.coercive,inv_div,div_eq_mul_inv,← mul_inv,inv_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total (1:ℝ) ((R.h i * d i)^2) with h|h
  · rw [min_eq_left h,inv_one]; exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h]; exact le_add_of_nonneg_left zero_le_one

lemma axial_step_bound : ∃ D > 0, ∀ᶠ i in R.l, step (d i) (N i) ≤ D * R.h i^(1/3:ℝ) := by
  obtain ⟨D,hD,hb⟩ := SmallBand.axial_uniform_inverse B
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [Z.axial_pos H,R.pos,Z.high,Z.axial_inside H] with i hp hh hn hr
  exact (scaled_step hp hh hn).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb _ (interior_subset hr)) (by norm_num)) (by positivity))

lemma axial_step_zero : Tendsto (fun i => step (d i) (N i)) R.l (𝓝 0) := by
  obtain ⟨D,_,hb⟩ := Z.axial_step_bound H
  apply squeeze_zero' _ hb
  · simpa only [mul_zero] using (R.rpow (by norm_num : (0:ℝ) < 1/3)).const_mul D
  exact ((Z.axial_pos H).and Z.nonzero).mono fun _ hi => (step_pos hi.1 hi.2).le
end Zone
end Corner.ShapeZone

-- Fibre-weighted version of Resonant.ShapeZone.Guard
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (AxialReady)
variable {B : AxialBlock v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub axial_moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}
namespace Zone
variable (Z : Zone v K γ d R N M) (H : AxialReady B K S γ C ε)
include Z H

lemma axial_centers_path (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (centers v d R N M) := by
  have hf := (ShapeBox.axial_data (Z.axial_inside H)).scale n
  have hh := hf.clm (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hr := hf.clm (ContinuousLinearMap.fst ℝ ℝ ℝ)
  exact ((Run.const R _ n (-v.a)).add (((hh.mul hr).mul (Run.fixed (Z.axial_cost_n H))).pow 2)).add
    ((hh.mul (Run.fixed Z.cost_m)).pow 2)

lemma axial_radii_path (A : ℝ) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (radii A d R) := by
  have hf := (ShapeBox.axial_data (Z.axial_inside H)).scale n
  exact (Run.const R _ n (A+1)).mul ((hf.clm (ContinuousLinearMap.snd ℝ ℝ ℝ)).pow 2)

lemma axial_guard :
    ContourJets.Guard R (fun _ => (0:Hub)) (axial_moved B S d R M) (centers v d R N M)
      (radii (coefficient S γ C) d R) := by
  refine ContourJets.guard (Z.axial_centers_path H 0) (Z.axial_radii_path H _ 0)
    (Z.axial_coercivity H) (Isolate.inv_sq R) ?_
  filter_upwards [Z.axial_point H,Z.axial_space H (coefficient S γ C),Z.bound] with i hi hs hb θ
  rw [ShapeBox.axial_moved_zero hi.valid,centers,radii,shift_zero]
  exact PairResolvent.axial_safe hi hs hb θ
end Zone
end Corner.ShapeZone

-- Fibre-weighted version of Resonant.ShapeZone.Project
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (AxialReady)
variable {B : AxialBlock v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub axial_moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}

def axial_pr (B : AxialBlock v P) (S : Scale) (A : ℝ) (n m : ℕ) (f : Wave) (p : Plane) :=
  ContourJets.project (B.op S m p) (mid v n m p) (rad A p) (rep f)

def axial_projected (B : AxialBlock v P) (S : Scale) (A : ℝ) (d : ι → ℝ) (R : Regime ι)
    (N M : ι → ℕ) (f : ι → Wave) (i : ι) (y : Hub) :=
  Orbit.action y.2 (axial_pr B S A (N i) (M i) (f i) (shift d R i y))

lemma axial_open_rim (J : B.Interval ε) (hq : q ∈ B.box ε)
    (H : Rim (B.levels q.1) q.2 n m (mid v n m q) (rad A q)) :
    ∀ᶠ p in 𝓝 q, Rim (B.levels p.1) p.2 n m (mid v n m p) (rad A p) := by
  have hc (k : ℕ) (s : Bool) : ContinuousAt (fun p : Plane => B.levels p.1 p.2 k m s) q :=
    (J.lip k m s).continuousOn.continuousAt ((B.isOpen_box ε).mem_nhds hq)
  have ha : ContinuousAt (mid v n m) q := (mid_smooth ..).continuous.continuousAt
  have hr : ContinuousAt (rad A) q := (rad_smooth ..).continuous.continuousAt
  have hb (s : Bool) : ∀ᶠ p in 𝓝 q, |B.levels p.1 p.2 n m s - mid v n m p| < rad A p :=
    ((hc n s).sub ha).abs.eventually_lt hr (H.both s)
  filter_upwards [(hc (n-1) true).eventually_lt (ha.sub hr) H.prev,
    (ha.add hr).eventually_lt (hc (n+1) false) H.next,hb false,hb true] with p ht hu hf hg
  exact ⟨ht,hu,by rintro (_|_) <;> assumption⟩
namespace Zone
variable (Z : Zone v K γ d R N M) (H : AxialReady B K S γ C ε)
include Z H

lemma axial_identify (f : ι → Wave) :
    ∀ᶠ i in R.l, ∀ᶠ y in 𝓝 (0:Hub),
      axial_projected B S (coefficient S γ C) d R N M f i y =
        ContourJets.project (axial_moved B S d R M i y) (centers v d R N M i y)
          (radii (coefficient S γ C) d R i y) (orbit f i y) := by
  filter_upwards [(Z.axial_guard H).good,ShapeBox.axial_regular (Z.axial_inside H) S M,Z.axial_box H]
    with i hi hr hb
  have hc := (centers_smooth v d R N M i).contDiffAt (x := 0)
  have hw := (radii_smooth (coefficient S γ C) d R i).contDiffAt (x := 0)
  have hm := PairOrbit.Clear.near hi hr.self_of_nhds hc hw
  have ht := (ShapeBox.shift_smooth d R i).contDiffAt (x := 0)
  have hp : B.OpenAt (shift d R i 0).1 (shift d R i 0).2 := by
    rw [shift_zero]; exact H.interval.at_point hb
  have hg := (hp.smooth S (M i)).comp (0:Hub) ht
  have hs := ht.continuousAt.eventually hp
  have hj : PairOrbit.Clear (B.op S (M i) (shift d R i 0)) (centers v d R N M i 0)
      (radii (coefficient S γ C) d R i 0) := by
    have hv := hp.self_of_nhds.toValid
    rw [shift_zero] at hv ⊢
    rw [ShapeBox.axial_moved_zero hv S] at hi
    exact hi
  have ha := PairOrbit.Clear.near (G := B.op S (M i) ∘ shift d R i) (x := 0)
    (c := centers v d R N M i) (d := radii (coefficient S γ C) d R i) hj hg hc hw
  filter_upwards [hs,ha,hm] with y hy h₀ h₁
  exact PairOrbit.action_project hy.toValid h₀ h₁ _

theorem axial_projected_path (hf : ∀ i, rapidWave (f i))
    (hu : Path R (fun _ => (0:Hub)) false n (orbit f)) :
    Path R (fun _ => (0:Hub)) false n (axial_projected B S (coefficient S γ C) d R N M f) := by
  refine (ContourJets.controlled (ShapeBox.axial_rotation (Z.axial_inside H) H.ground.potential Z.cost_m n)
    (Z.axial_centers_path H n) (Z.axial_radii_path H _ n) hu (Z.axial_guard H) ?_).congr (Z.axial_identify H f)
  filter_upwards [ShapeBox.axial_regular (Z.axial_inside H) S M] with i hi
  exact ⟨hi,Eventually.of_forall fun _ => (centers_smooth ..).contDiffAt,
    Eventually.of_forall fun _ => (radii_smooth ..).contDiffAt,
    Eventually.of_forall fun _ => (orbit_smooth hf i).contDiffAt⟩
end Zone
end Corner.ShapeZone

-- Fibre-weighted version of Resonant.ShapeZone.Gram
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
variable {B : AxialBlock v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}
open Quartic
variable {U F : ι → Wave} {Y Z₀ : ι → Meridian.H}

def axial_wave (B : AxialBlock v P) (n m : ℕ) (p : Plane) :=
  ShapeFrame.axial_waves B p.1 p.2 n m

def axial_flight (B : AxialBlock v P) (d : ι → ℝ) (R : Regime ι) (N M : ι → ℕ) (i : ι) (y : Hub) :=
  Orbit.action y.2 (rep (axial_wave B (N i) (M i) (shift d R i y)))

def AxialClose (B : AxialBlock v P) (d : ι → ℝ) (R : Regime ι) (N M : ι → ℕ) :=
  Tendsto (fun i => waveNorm (ShapeFrame.seed v (N i) -
    axial_wave B (N i) (M i) (d i,R.h i))) R.l (𝓝 0)

lemma axial_coordinates (J : B.Interval ε) (hp : p ∈ B.box ε) (hs : S.L.potential = v.lower)
    (hr : 0 < rad A p) (hn : n ≠ 0)
    (H : Rim (B.levels p.1) p.2 n m (mid v n m p) (rad A p)) :
    ShapeFrame.Coordinates (axial_wave B n m p)
      (axial_pr B S A n m (ShapeFrame.seed v n) p)
      (axial_pr B S A n m (star (ShapeFrame.seed v n)) p)
      ‖bracket (ShapeFrame.seed v n) (axial_wave B n m p)‖
      (bracket (star (axial_wave B n m p)) (ShapeFrame.seed v n)) := by
  have hd := (J.regular _ hp.1 _ hp.2).toValid
  have ho := fun k => (B.exact_levels hd).ordered k m
  have he := ShapeFrame.choice B.cal H hn hs hd ho
  exact ShapeFrame.coordinates H hn hr hs hd ho he.1 (ShapeFrame.seed_rapid B.cal n) he.2
end Corner.ShapeZone

-- Fibre-weighted version of Resonant.ShapeZone.Flight
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (AxialReady)
variable {B : AxialBlock v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}
namespace Zone
variable (Z : Zone v K γ d R N M) (H : AxialReady B K S γ C ε)
include Z H

lemma axial_local_coordinates :
    ∀ᶠ i in R.l, ∀ᶠ y in 𝓝 (0:Hub),
      ShapeFrame.Coordinates (axial_wave B (N i) (M i) (shift d R i y))
        (axial_pr B S (coefficient S γ C) (N i) (M i) (ShapeFrame.seed v (N i)) (shift d R i y))
        (axial_pr B S (coefficient S γ C) (N i) (M i) (star (ShapeFrame.seed v (N i))) (shift d R i y))
        ‖bracket (ShapeFrame.seed v (N i)) (axial_wave B (N i) (M i) (shift d R i y))‖
        (bracket (star (axial_wave B (N i) (M i) (shift d R i y))) (ShapeFrame.seed v (N i))) := by
  filter_upwards [Z.axial_box H,Z.axial_rim H,Z.nonzero,Z.axial_point H] with i hb hr hn hi
  have hs : Tendsto (shift d R i) (𝓝 0) (𝓝 (d i,R.h i)) := by
    rw [← shift_zero d R i]
    exact (ShapeBox.shift_smooth d R i).continuous.continuousAt
  have hg := axial_open_rim (A := coefficient S γ C) (m := M i) (n := N i) H.interval hb hr
  filter_upwards [hs.eventually hg,hs.eventually ((B.isOpen_box ε).eventually_mem hb)] with y hy hx
  exact axial_coordinates H.interval hx H.ground.potential (width_pos hi.coefficient_pos hx.2.1) hn hy

lemma axial_gram (hl : AxialClose B d R N M) :
    Tendsto (fun i => ShapeFrame.measure
      (axial_projected B S (coefficient S γ C) d R N M (fun k => ShapeFrame.seed v (N k)) i 0)
      (axial_projected B S (coefficient S γ C) d R N M (fun k => star (ShapeFrame.seed v (N k))) i 0))
      R.l (𝓝 (1,0)) := by
  unfold axial_projected
  simp only [ShapeFrame.measure_map,shift_zero]
  apply gram_limit (U := fun i => axial_wave B (N i) (M i) (d i,R.h i))
    (fun i => ShapeFrame.seed_rapid B.cal (N i)) _ hl
  filter_upwards [Z.axial_local_coordinates H] with i hi
  simpa only [shift_zero] using hi.self_of_nhds

theorem axial_flight_path (hl : AxialClose B d R N M) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (axial_flight B d R N M) := by
  have ht := leading_path B.cal (Z.axial_cost_n H) n
  have hf (i : ι) := ShapeFrame.seed_rapid B.cal (N i)
  have hx := Z.axial_projected_path H hf ht.1
  have hy := Z.axial_projected_path H (fun i => star_rapid (hf i)) ht.2
  apply ShapeFrame.oriented_path hx hy (Z.axial_gram H hl)
  filter_upwards [Z.axial_local_coordinates H] with i hi
  filter_upwards [hi] with y he
  exact he.act (Orbit.action y.2)
end Zone
end Corner.ShapeZone

-- Fibre-weighted version of Resonant.ShapeZone.Core
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (AxialReady)
variable {B : AxialBlock v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}

lemma axial_core (H : AxialReady B K S γ C ε) (hi : I ⊆ K) (hc : c ≤ γ/16)
    (hd : ∀ᶠ i in R.l, d i ∈ I)
    (he : ∀ᶠ i in R.l, NearEnergy v (B.Y (d i)) (B.levels (d i)) c (R.h i) (N i) (M i))
    (hn : ∀ᶠ i in R.l, High (R.h i) (N i)) : Core v I γ d R N M := by
  let A := ShapeSpeed.majorant v S γ C C
  have ht : Tendsto (fun i => A * (R.h i)^2) R.l (𝓝 0) := by
    simpa using (R.zero.pow 2).const_mul A
  refine ⟨hd,?_,hn⟩
  filter_upwards [hd,he,R.down.eventually (Ioo_mem_nhdsGT H.interval.positive),
    ht.eventually (ge_mem_nhds (div_pos H.ground.pos (by norm_num : (0:ℝ)<16)))] with i hr he hh ht
  have hb := H.level (show c ≤ γ/8 by linarith only [H.ground.pos,hc]) (hi hr) hh he
  change Rungs.cell v (B.Y (d i)) (R.h i) (N i) (M i) ≤ γ/8
  rw [← compare_eq (B.beta (interior_subset (H.inside (hi hr))))]
  rcases he.2 with hf|⟨s,hs⟩
  · linarith only [hc,H.ground.pos,(abs_le.mp hf).2]
  unfold A at ht
  linarith only [(abs_le.mp (hb s)).1,(abs_le.mp hs).2,hc,ht]
end Corner.ShapeZone

-- Fibre-weighted version of Resonant.ShapeZone.Recenter
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (AxialReady)
variable {B : AxialBlock v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}
open Isolate (from_move)
variable {b₀ : Bool} {F : ι → Plane → Wave}

def AxialLeading (B : AxialBlock v P) (K : Set ℝ) (γ : ℝ) :=
  ∀ {ι : Type} {d : ι → ℝ} {R : Regime ι} {N M : ι → ℕ},
    Zone v K γ d R N M → AxialClose B d R N M

lemma Core.axial_control (Z : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : AxialReady B K S γ C ε) (hl : AxialLeading B K γ) :
    Controlled R (fun _ => (0:Hub)) (axial_flight B d R N M) := by
  intro w hw n
  have he := Z.shifted hk hi H.ground.pos (zero_of_near hw)
  exact bundle_path (F := fun i => axial_wave B (N i) (M i)) hw (he.axial_flight_path H (hl he) n)
end Corner.ShapeZone
