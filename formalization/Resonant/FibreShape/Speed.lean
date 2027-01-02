module
public import Resonant.FibreShape.Matrix
public import Resonant.ShapeStrip.Lipschitz
public import Resonant.ShapeStrip.Slices
public import Resonant.ShapeSpeed.Path
public import Resonant.ShapeSpeed.Energy
public import Resonant.ShapeSpeed.Selector
public import Resonant.ShapeSpeed.Rates
public import Resonant.ShapeSpeed.Uniform
public import Resonant.ShapeSpeed.Apply

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeStrip.Lipschitz
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
variable {B : AxialBlock v P}
namespace AxialBlock

def op (B : AxialBlock v P) (S : Scale) (m : ℕ) (q : Plane) :=
  operator S (B.Y q.1) q.2 m

lemma OpenAt.smooth (H : B.OpenAt ρ h) (S : Scale) (m : ℕ) :
    ContDiffAt ℝ ∞ (B.op S m) (ρ,h) := by
  have hc : ContDiff ℝ ∞ (fun q : Plane => (((q.2*q.1)^2:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_snd.mul contDiff_fst).pow 2)
  have ht : ContDiff ℝ ∞ (fun q : Plane => (((q.2*m)^2:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_snd.mul contDiff_const).pow 2)
  have hs : ContDiff ℝ ∞ (fun q : Plane => central S (B.Y q.1) q.2) :=
    ((contDiff_const.add ((Orbit.smooth_span (E := Op S) (square (X S.A))).comp hc)).add
      contDiff_const).add contDiff_const
  exact (hs.contDiffAt.add (H.patch_smooth S)).add
    ((Orbit.smooth_span (E := Op S) (base S)).comp ht).contDiffAt

def box (B : AxialBlock v P) (ε : ℝ) := interior B.K ×ˢ Ioo (0:ℝ) ε

lemma isOpen_box (B : AxialBlock v P) (ε : ℝ) : IsOpen (B.box ε) :=
  isOpen_interior.prod isOpen_Ioo

structure Interval (B : AxialBlock v P) (ε : ℝ) : Prop where
  positive : 0 < ε
  regular : ∀ ρ ∈ interior B.K, ∀ h ∈ Ioo 0 ε, B.Regular ρ h

lemma interval (B : AxialBlock v P) : ∃ ε, B.Interval ε := by
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp B.regular
  exact ⟨ε,hε,fun _ hr _ hh => he hh _ (interior_subset hr)⟩
namespace Interval
variable (J : B.Interval ε)
include J

lemma at_point (hq : q ∈ B.box ε) : B.OpenAt q.1 q.2 :=
  ((B.isOpen_box ε).eventually_mem hq).mono fun _ ht => J.regular _ ht.1 _ ht.2

lemma ordered (hq : q ∈ B.box ε) (n m : ℕ) (s : Bool) :
    COrdered v (B.Y q.1) q.2 m (modeIndex n s) (B.levels q.1 q.2 n m s) :=
  (B.exact_levels (J.regular q.1 hq.1 q.2 hq.2).toValid).ordered n m s

theorem lip (n m : ℕ) (s : Bool) :
    LocallyLipschitzOn (B.box ε) (fun q => B.levels q.1 q.2 n m s) := by
  refine OpTime.level_lip B.cal (M := fun q : Plane => B.Y q.1) (H := Prod.snd)
    (fun _ hq => (J.regular _ hq.1 _ hq.2).toValid) (fun _ hq => J.ordered hq n m s) ?_
  intro S _ q hq
  obtain ⟨K,V,ht,hl⟩ :=
    (((J.at_point hq).smooth S m).hasStrictFDerivAt_fderiv (by simp)).exists_lipschitzOnWith
  exact ⟨K,V,mem_nhdsWithin_of_mem_nhds ht,hl⟩
end Interval
end AxialBlock
end Corner.ShapeStrip

-- Fibre-weighted version of Resonant.ShapeStrip.Slices
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
variable {B : AxialBlock v P}
namespace AxialBlock.Interval
variable (J : B.Interval ε)
include J

lemma vertical (hr : ρ ∈ interior B.K) :
    OpTime.Interval v (B.Y ρ) (B.levels ρ) ε :=
  ⟨fun _ hh => (J.regular _ hr _ hh).toRegular,fun h hh =>
    J.ordered (q := (ρ,h)) ⟨hr,hh⟩⟩

lemma ae_time (hr : ρ ∈ interior B.K) :
    ∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m s,
      DifferentiableAt ℝ (fun a => B.levels ρ a n m s) h :=
  (J.vertical hr).ae B.cal

lemma fixed (hh : h ∈ Ioo 0 ε) (n m : ℕ) (s : Bool) :
    LocallyLipschitzOn (interior B.K) (fun r => B.levels r h n m s) := by
  intro x hx
  obtain ⟨D,V,hs,hl⟩ := J.lip n m s (show (x,h) ∈ B.box ε from ⟨hx,hh⟩)
  have hu : Tendsto (fun y => (y,h)) (𝓝[interior B.K] x) (𝓝[B.box ε] (x,h)) :=
    (show ContinuousWithinAt (fun y => (y,h)) (interior B.K) x by fun_prop).tendsto_nhdsWithin
      (fun _ hy => ⟨hy,hh⟩)
  refine ⟨D,_,hu hs,LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  simpa [Prod.dist_eq] using hl.dist_le_mul (y,h) hy (z,h) hz

lemma ae_shape (hk : K ⊆ interior B.K) (hh : h ∈ Ioo 0 ε) :
    ∀ᵐ ρ ∂volume.restrict K, ∀ n m s,
      DifferentiableAt ℝ (fun r => B.levels r h n m s) ρ := by
  apply ae_restrict_of_ae_restrict_of_subset hk
  simp_rw [ae_all_iff]
  intro n m s
  exact (ae_restrict_iff' isOpen_interior.measurableSet).mpr
    (LocallyLipschitzOn.ae_differentiableAt_of_mem (J.fixed hh n m s) isOpen_interior)
end AxialBlock.Interval
end Corner.ShapeStrip

-- Fibre-weighted version of Resonant.ShapeSpeed.Path
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

def axial_matrix (B : AxialBlock v P) (S : Scale) (i j : Axis) (q : Plane) : Strip.Field :=
  Strip.correction S (B.Y q.1) q.2 i j

def axial_rate (B : AxialBlock v P) (S : Scale) (σ : Bool) (q : Plane) (i j : Axis) :=
  FormSpeed.dot (axial_matrix B S i j ∘ path σ q) 0

def axial_variation (B : AxialBlock v P) (S : Scale) (σ : Bool) (q : Plane) : Op S :=
  ∑ i, ∑ j, entry S (axial_rate B S σ q i j) i j

lemma axial_patch_deriv (H : B.OpenAt q.1 q.2) (u : graph S.A) (σ : Bool) :
    HasDerivAt (fun t => energy (patch S (B.Y (path σ q t).1) (path σ q t).2) u)
      (energy (axial_variation B S σ q) u) 0 := by
  simp only [energy,patch,axial_variation,sum_apply,inner_sum,Complex.re_sum]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    FormSpeed.entry_deriv (along_path (F := axial_matrix B S i j) (q := q)
      (H.local_field S i j) σ) u i j
end Corner.ShapeSpeed

-- Fibre-weighted version of Resonant.ShapeSpeed.Energy
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

lemma axial_center_deriv (B : AxialBlock v P) (σ : Bool) (q : Plane) (u : graph S.A) :
    HasDerivAt (fun t => energy (central S (B.Y (path σ q t).1) (path σ q t).2) u)
      (2 * angularEnergy (B.Y q.1) q.2 u) 0 := by
  simp_rw [Rungs.central_eq]
  rw [angularEnergy,← mul_assoc]
  exact ((((stretch σ q).sub_const 1).mul_const (‖Meridian.X S.A u‖^2)).const_add
    (‖u‖^2)).sub_const (S.d * Rayleigh.mass u)

lemma axial_operator_deriv (H : B.OpenAt q.1 q.2) (u : graph S.A) (σ : Bool) (m : ℕ) :
    HasDerivAt (fun t => energy (B.op S m (path σ q t)) u)
      (2 * angularEnergy (B.Y q.1) q.2 u + energy (axial_variation B S σ q) u +
        (2 * spin σ q.2 m) * Rayleigh.mass u) 0 := by
  simp only [AxialBlock.op,← Rungs.endpoint,Rungs.along,one_mul]
  exact ((axial_center_deriv B σ q u).add (axial_patch_deriv H u σ)).add
    ((axis_deriv σ q m).mul_const (Rayleigh.mass u))
end Corner.ShapeSpeed

-- Fibre-weighted version of Resonant.ShapeSpeed.Selector
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

def axial_value (B : AxialBlock v P) (n m : ℕ) (τ : Bool) (q : Plane) :=
  B.levels q.1 q.2 n m τ

theorem axial_select (H : B.OpenAt q.1 q.2) (hs : S.L.potential = v.lower)
    (hd : HasDerivAt (axial_value B n m τ ∘ path σ q) a 0) :
    ∃ u : graph S.A, u ≠ 0 ∧ equation (B.op S m q) (axial_value B n m τ q) u ∧
      2 * angularEnergy (B.Y q.1) q.2 u + energy (axial_variation B S σ q) u +
        2 * spin σ q.2 m * Rayleigh.mass u = a * Rayleigh.mass u := by
  let F := B.op S m ∘ path σ q
  let g := axial_value B n m τ ∘ path σ q
  have hf : ContDiffAt ℝ ∞ F 0 :=
    (show ContDiffAt ℝ ∞ (B.op S m) (path σ q 0) by rw [basepoint]; exact H.smooth S m).comp
      0 (smooth_path σ q).contDiffAt
  have hb := H.self_of_nhds.toValid.bound S
  have he : F 0 = (hb.problem m).T := by simp only [F,Function.comp_apply,basepoint]; rfl
  have hw : ∀ᶠ t in 𝓝 (0:ℝ), ∃ w, ‖w‖ = 1 ∧ Motion.Mode (F t) (g t) w := by
    have hl : Tendsto (path σ q) (𝓝 0) (𝓝 q) := by
      simpa using (smooth_path σ q).continuous.tendsto 0
    filter_upwards [hl.eventually H] with t hr
    exact Motion.unit (OpTime.ordered hs hr.toValid
      ((B.exact_levels hr.toValid).ordered n m τ))
  obtain ⟨u,hn,hu,hd'⟩ := selector (Q := hb.problem m) (F := F) (g := g) he hf hd hw
  simp only [F,g,Function.comp_apply,basepoint] at hu
  exact ⟨u,hn,hu,(axial_operator_deriv H u σ m).unique hd'⟩

lemma axial_estimate (H : B.OpenAt q.1 q.2)
    (G : LevelAt v S (B.Y q.1) q.2 γ C (axial_value B n m τ q) n m)
    (V : Compressed (B.Y q.1) q.2 (axial_variation B S σ q) D)
    (hd : HasDerivAt (axial_value B n m τ ∘ path σ q) a 0) :
    |a - 2*((meridianK (B.Y q.1) q.2 n)^2 + spin σ q.2 m)| ≤ cost v S γ C D * q.2^2 := by
  obtain ⟨u,hz,he,hu⟩ := axial_select H G.ground.potential hd
  have h₁ : ModeAt v S (B.Y q.1) q.2 γ C (axial_value B n m τ q) n m u := ⟨G,he⟩
  have hp := Rayleigh.mass_pos hz
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,abs_le,cost]
  constructor <;> linarith only [abs_le.mp h₁.kinetic_bound,abs_le.mp (h₁.small_form V),hu]
end Corner.ShapeSpeed

-- Fibre-weighted version of Resonant.ShapeSpeed.Rates
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

structure AxialControl (B : AxialBlock v P) (S : Scale) (q : Plane) (γ C D : ℝ) : Prop
    extends GroundBand.Comparison v S (B.Y q.1) q.2 γ C where
  reg : B.OpenAt q.1 q.2
  inside : q.1 ∈ B.K
  dot : ∀ σ, Compressed (B.Y q.1) q.2 (axial_variation B S σ q) D
namespace AxialControl
variable (H : AxialControl B S (ρ,h) γ C D)
include H

lemma ordered (n m : ℕ) (s : Bool) :
    COrdered v (B.Y ρ) h m (modeIndex n s) (B.levels ρ h n m s) :=
  (B.exact_levels H.valid).ordered n m s

lemma band (hc : c ≤ γ/8) (hn : NearEnergy v (B.Y ρ) (B.levels ρ) c h n m) (τ : Bool) :
    LevelAt v S (B.Y ρ) h γ C (axial_value B n m τ (ρ,h)) n m :=
  H.near H.ordered (B.beta H.inside) hc hn τ

theorem time (hc : c ≤ γ/8) (hn : NearEnergy v (B.Y ρ) (B.levels ρ) c h n m)
    (hd : DifferentiableAt ℝ (fun t => B.levels ρ t n m τ) h) :
    WaveSpeed (B.Y ρ) (B.levels ρ) h (cost v S γ C D) n m τ :=
  ⟨hd,axial_estimate (q := (ρ,h)) H.reg (H.band hc hn τ) (H.dot true) (scale_deriv hd)⟩

theorem shape (hc : c ≤ γ/8) (hn : NearEnergy v (B.Y ρ) (B.levels ρ) c h n m)
    (hd : DifferentiableAt ℝ (fun r => B.levels r h n m τ) ρ) :
    |logD 1 (fun r => B.levels r h n m τ) ρ - 2*(meridianK (B.Y ρ) h n)^2| ≤
      cost v S γ C D*h^2 := by
  have he := axial_estimate (q := (ρ,h)) H.reg (H.band hc hn τ) (H.dot false) (scale_deriv hd)
  simpa only [spin,Bool.false_eq_true,↓reduceIte,add_zero] using he
end AxialControl
end Corner.ShapeSpeed

-- Fibre-weighted version of Resonant.ShapeSpeed.Uniform
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

structure AxialUniform (B : AxialBlock v P) (K : Set ℝ) (S : Scale) (γ C D ε : ℝ) : Prop where
  compact : IsCompact K
  inside : K ⊆ interior B.K
  interval : B.Interval ε
  point : ∀ ρ ∈ K, ∀ h ∈ Ioo 0 ε, AxialControl B S (ρ,h) γ C D
namespace AxialUniform
variable (H : AxialUniform B K S γ C D ε)
include H

lemma lip (n m : ℕ) (τ : Bool) :
    LocallyLipschitzOn (K ×ˢ Ioo 0 ε) (fun q => B.levels q.1 q.2 n m τ) :=
  (H.interval.lip n m τ).mono (Set.prod_mono_left H.inside)

lemma level (hc : c ≤ γ/8) (hr : ρ ∈ K) (hh : h ∈ Ioo 0 ε)
    (hn : NearEnergy v (B.Y ρ) (B.levels ρ) c h n m) (τ : Bool) :
    |B.levels ρ h n m τ - waveCompare v (B.Y ρ) h n m| ≤ majorant v S γ C D*h^2 := by
  have he := H.point _ hr _ hh
  exact (GroundBand.close he.toComparison he.ordered (B.beta he.inside) hc hn τ).trans
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (sq_nonneg _))

theorem time (hc : c ≤ γ/8) (hr : ρ ∈ K) :
    ∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m, NearEnergy v (B.Y ρ) (B.levels ρ) c h n m →
      ∀ τ, WaveSpeed (B.Y ρ) (B.levels ρ) h (majorant v S γ C D) n m τ := by
  filter_upwards [H.interval.ae_time (H.inside hr),ae_restrict_mem measurableSet_Ioo] with h hd hh
  intro n m hn τ
  have he := (H.point _ hr _ hh).time hc hn (hd n m τ)
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_right (below ..) (sq_nonneg _))⟩

theorem shape (hc : c ≤ γ/8) (hh : h ∈ Ioo 0 ε) :
    ∀ᵐ ρ ∂volume.restrict K, ∀ n m, NearEnergy v (B.Y ρ) (B.levels ρ) c h n m →
      ∀ τ, DifferentiableAt ℝ (fun r => B.levels r h n m τ) ρ ∧
        |logD 1 (fun r => B.levels r h n m τ) ρ - 2*(meridianK (B.Y ρ) h n)^2| ≤
          majorant v S γ C D*h^2 := by
  filter_upwards [H.interval.ae_shape H.inside hh,ae_restrict_mem H.compact.measurableSet] with ρ hd hr
  intro n m hn τ
  exact ⟨hd n m τ,((H.point _ hr _ hh).shape hc hn (hd n m τ)).trans
    (mul_le_mul_of_nonneg_right (below ..) (sq_nonneg _))⟩
end AxialUniform
end Corner.ShapeSpeed

-- Fibre-weighted version of Resonant.ShapeSpeed.Apply
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : AxialBlock v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open GroundForm

def AxialTestedBlock (B : AxialBlock v P) (K : Set ℝ) (S : Scale) :=
  ∃ k : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K,
    Estimates h C k (Strip.correction S (B.Y ρ) h) ∧
    ∀ σ, Estimates h C k (axial_rate B S σ (ρ,h))

lemma axial_compact_factor (B : AxialBlock v P) :
    ∃ D > 0, ∀ ρ ∈ B.K, Rungs.constant (B.Y ρ) ≤ D := by
  have he (ρ : ℝ) (hr : ρ ∈ B.K) : 0 < min 1 ρ :=
    lt_min one_pos (B.smooth (B.inside hr)).1
  have hc : ContinuousOn (fun x : ℝ => (min 1 x)⁻¹) B.K :=
    (show Continuous (fun x : ℝ => min 1 x) by fun_prop).continuousOn.inv₀ fun x hx => (he x hx).ne'
  obtain ⟨D,hD⟩ := B.compact.exists_bound_of_continuousOn hc
  exact ⟨|D|+1,by positivity,fun x hx =>
    (le_abs_self _).trans ((hD x hx).trans ((le_abs_self _).trans (by linarith)))⟩

lemma axial_controls (G : Rungs.Ground v S γ) (hk : K ⊆ interior B.K) (H : AxialTestedBlock B K S) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, AxialControl B S (ρ,h) γ D D := by
  obtain ⟨k,C,hC,hE⟩ := H
  obtain ⟨A,hA,ha⟩ := axial_compact_factor B
  let D := GroundForm.total S C A k
  have hd : 0 < D := total_pos S hC hA k
  have ht : Tendsto (fun h => loss D (margin S γ) * h^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 2).const_mul (loss D (margin S γ)))
  refine ⟨D,hd,?_⟩
  have hg := margin_pos G
  filter_upwards [B.open_at,hE,(tiny C A k).eventually (ge_mem_nhds (lt_min hd hg)),
    ht.eventually (ge_mem_nhds zero_lt_one),self_mem_nhdsWithin] with h ho he hb ht' hh ρ hr
  obtain ⟨hp,hq⟩ := he ρ hr
  have hu := ho ρ (hk hr)
  have hl := interior_subset (hk hr)
  have hm := B.smooth (B.inside hl)
  have hf := ha ρ hl
  obtain ⟨hx,hy⟩ := le_min_iff.mp hb
  exact ⟨⟨G,hu.self_of_nhds.toValid,relative_patch hm (le_of_lt hh) hf hp hg.le hy,
    hp.compressed B.cal G hm (le_of_lt hh) hf hx,ht'⟩,hu,hl,
    fun σ => (hq σ).compressed B.cal G hm (le_of_lt hh) hf hx⟩

theorem axial_apply_tests (G : Rungs.Ground v S γ) (hc : IsCompact K)
    (hk : K ⊆ interior B.K) (H : AxialTestedBlock B K S) :
    ∃ D > 0, ∃ ε, AxialUniform B K S γ D D ε := by
  obtain ⟨D,hD,he⟩ := axial_controls G hk H
  obtain ⟨ε,hε,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨δ,J⟩ := B.interval
  exact ⟨D,hD,min ε δ,hc,hk,⟨lt_min hε J.positive,fun ρ hr h hh =>
    J.regular ρ hr h ⟨hh.1,lt_of_lt_of_le hh.2 (min_le_right ..)⟩⟩,fun ρ hr h hh =>
      hb (show h ∈ Ioo 0 ε from ⟨hh.1,lt_of_lt_of_le hh.2 (min_le_left ..)⟩) ρ hr⟩
end Corner.ShapeSpeed
