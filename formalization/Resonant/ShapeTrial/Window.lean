module
public import Resonant.ShapePeel.Global
public import Resonant.ShapeZone.Bounds
public import Resonant.Truncated.Linear

@[expose] public noncomputable section
namespace Corner.ShapeTrial
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeAmp ShapeFlow ShapePencil
open ShapeODE (Profile Sector Growing)
open Ripple (Limited radial radial_ground)
open ShapeZone (step momentum)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h x z r s c C ρ ε δ : ℝ} {l m n j i : ℕ}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}

/-- A compact set of allowed shapes and an upper bound for the momentum. -/
structure Slab (I : Set ℝ) where
  K : Set ℝ
  cap : ℝ
  compact : IsCompact K
  inside : K ⊆ I
  positive : ∀ ρ ∈ K, 0 < ρ

structure Window {I : Set ℝ} (D : Slab I) where
  ρ : ℝ
  h : ℝ
  n : ℕ
  mem : ρ ∈ D.K
  pos : 0 < h
  small : h ≤ 1
  nz : n ≠ 0
  slow : step ρ n ≤ 1
  bound : momentum ρ h n ≤ D.cap

variable {D : Slab I} {q : Window D}

namespace Window
variable (q : Window D)

def t := step q.ρ q.n
def k := momentum q.ρ q.h q.n
def p : Plane := (q.ρ,q.k)
def center (v : Normal) := -v.a + q.k^2
def mode (f : Wave) := ShapeFrame.spin q.n f

lemma hp : q.p ∈ Sector I := ⟨D.inside q.mem,trivial⟩
lemma shape_pos : 0 < q.ρ := D.positive _ q.mem
lemma t_pos : 0 < q.t := ShapeZone.step_pos q.shape_pos q.nz

lemma k_pos : 0 < q.k := by
  have := q.shape_pos
  have := q.pos
  have := q.nz
  unfold k momentum
  positivity

lemma time_eq : q.t * q.k = q.h := by
  rw [t,ShapeZone.step_eq q.pos.ne']
  exact div_mul_cancel₀ _ q.k_pos.ne'

lemma time_c : (q.t:ℂ) * mom q.p = (q.h:ℂ) := by
  change (q.t:ℂ) * (q.k:ℂ) = _
  exact_mod_cast q.time_eq

lemma vel_eq : vel q.p = (q.h:ℂ) * (Complex.I * (q.n:ℂ)) := by
  have hr := q.shape_pos
  simp only [vel,mom,p,k,momentum,Complex.ofReal_mul,Complex.ofReal_natCast]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

lemma mode_rapid (hf : rapidWave f) : rapidWave (q.mode f) := ShapeFrame.spin_rapid _ hf

end Window

def limit (D : Slab I) : Filter (Window D) :=
  comap Window.h (𝓝[>] (0:ℝ))

lemma toward : Tendsto Window.h (limit D) (𝓝[>] (0:ℝ)) := tendsto_comap

lemma limited {d : Plane → ℂ} (hd : Scalar I d) (D : Slab I) :
    Limited (fun q : Window D => d q.p) := by
  have hc := D.compact.prod (isCompact_Icc (a := 0) (b := D.cap))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (f := d) (fun _ hp => (hd _ ⟨D.inside hp.1,trivial⟩).continuousAt.continuousWithinAt)
  exact ⟨|C|+1,by positivity,fun q =>
    (hC q.p ⟨q.mem,q.k_pos.le,q.bound⟩).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

lemma time_limited (n : ℕ) : Limited (fun q : Window D => (q.h:ℂ)^n) := by
  refine ⟨1,one_pos,fun q => ?_⟩
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  exact pow_le_one₀ q.pos.le q.small

lemma step_limited (n : ℕ) : Limited (fun q : Window D => (q.t:ℂ)^n) := by
  refine ⟨1,one_pos,fun q => ?_⟩
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg q.t_pos.le]
  exact pow_le_one₀ q.t_pos.le q.slow

lemma time_bound : Limited (fun q : Window D => (q.h:ℂ)) := by
  simpa only [pow_one] using time_limited (D := D) 1

lemma step_bound : Limited (fun q : Window D => (q.t:ℂ)) := by
  simpa only [pow_one] using step_limited (D := D) 1

end Corner.ShapeTrial
