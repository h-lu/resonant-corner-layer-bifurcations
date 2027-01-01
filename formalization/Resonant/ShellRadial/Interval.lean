module
public import Resonant.ShellRadial.Chain

@[expose] public noncomputable section
namespace Corner.ShellRadial
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}

abbrev band := Icc (1/2:ℝ) (3/2)
abbrev interiorR := Ioo (1/2:ℝ) (3/2)

structure Profile (f : Line) : Prop where
  reg : ∀ r ∈ band, ContDiffAt ℝ 2 f r
  left : deriv f (1/2) = 0
  right : deriv f (3/2) = 0

lemma Profile.cont (hf : Profile f) : ContinuousOn f band :=
  fun _ hr => (hf.reg _ hr).continuousAt.continuousWithinAt

lemma band_pos (hr : r ∈ band) : 0 < r := lt_of_lt_of_le (by norm_num) hr.1

lemma inner_band : interiorR ⊆ band := Ioo_subset_Icc_self

lemma closure_I : closure interiorR = band := closure_Ioo (by norm_num)

lemma scale_norm (hy : y ∈ sphere N) (hr : r ∈ band) : ‖r • y‖ = r := by
  rw [norm_smul,unit_iff.mp hy,mul_one,Real.norm_of_nonneg (band_pos hr).le]

lemma scale_in (hy : y ∈ sphere N) (hr : r ∈ interiorR) : r • y ∈ (shell N).Ω := by
  change ‖r • y‖ ∈ interiorR
  rwa [scale_norm hy (inner_band hr)]

lemma scale_closed (hy : y ∈ sphere N) (hr : r ∈ band) : r • y ∈ (shell N).closed := by
  have hm : MapsTo (fun r : ℝ => r • y) interiorR (shell N).Ω := fun _ h => scale_in hy h
  rw [← closure_I] at hr
  exact hm.closure (continuous_id.smul continuous_const) hr

lemma scale_frontier (hy : y ∈ sphere N) (hr : r = 1/2 ∨ r = 3/2) :
    r • y ∈ frontier (shell N).Ω := by
  have hb : r ∈ band := by rcases hr with rfl|rfl <;> norm_num [band]
  rw [frontier,shell_open.interior_eq]
  refine ⟨scale_closed hy hb,?_⟩
  change ¬ ‖r • y‖ ∈ interiorR
  rw [scale_norm hy hb]
  rcases hr with rfl|rfl <;> simp [interiorR]

lemma dir_scale (hy : y ∈ sphere N) (hr : r ∈ band) : direction (r • y) = y := by
  rw [direction,scale_norm hy hr,inv_smul_smul₀ (band_pos hr).ne']

lemma lift_scale (hy : y ∈ sphere N) (hr : r ∈ band) (f : Line) (p : Field N) :
    angularLift f p (r • y) = f r * p y := by
  change f ‖r • y‖ * p (direction (r • y)) = _
  rw [dir_scale hy hr,scale_norm hy hr]

lemma endpoint_deriv (hψ : ClassicalField (shell N) ψ) (hy : y ∈ sphere N)
    (hr : r = 1/2 ∨ r = 3/2) : fderiv ℝ ψ (r • y) y = 0 := by
  have hx := scale_frontier hy hr
  have hb : r ∈ band := by rcases hr with rfl|rfl <;> norm_num [band]
  rcases hr with hr|hr
  · have h := hψ.2 _ hx _ (inner_normal hx ((scale_norm hy hb).trans hr))
    rwa [dir_scale hy hb,map_neg,neg_eq_zero] at h
  have h := hψ.2 _ hx _ (outer_normal hx ((scale_norm hy hb).trans hr))
  rwa [dir_scale hy hb] at h


end Corner.ShellRadial
