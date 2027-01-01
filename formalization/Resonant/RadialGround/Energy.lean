module
public import Resonant.RadialGround.Uniqueness

@[expose] public noncomputable section
namespace Corner.RadialGround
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
open ShellRadial
variable {φ η : Line} {j : ℕ}

def potential (L : ℝ) (V : Line) : Line := fun r => L/r^2+V r

lemma potential_cont (hc : ContinuousOn V₀ band) (L : ℝ) :
    ContinuousOn (potential L V₀) band :=
  (continuousOn_const.div (continuousOn_id.pow 2) (fun _ hr =>
    pow_ne_zero _ (band_pos hr).ne')).add hc

lemma constant : Profile 1 :=
  ⟨fun _ _ => contDiffAt_const,by simp,by simp⟩

lemma energy_formula (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : Profile f) (L : ℝ) :
    ShellRadial.energy N h L V₀ f =
      radialInt N (potential L V₀ * (f*f)) + h^2 * dot N (deriv f) (deriv f) := by
  have hu : op N h L V₀ 1 = potential L V₀ := by
    funext r
    simp [op,potential]
  simpa only [one_mul,hu,dot] using transform hN hh hc constant hf L

lemma rad_add (N : ℕ) (hf : ContinuousOn f band) (hg : ContinuousOn g band) :
    radialInt N (f+g) = radialInt N f + radialInt N g := by
  simp only [unshift,Pi.add_apply,mul_add,integral_add (rad_int N hf) (rad_int N hg)]

lemma rad_mono (N : ℕ) (hf : ContinuousOn f band) (hg : ContinuousOn g band)
    (he : ∀ r ∈ interiorR, f r ≤ g r) : radialInt N f ≤ radialInt N g := by
  rw [unshift,unshift]
  apply setIntegral_mono_on (rad_int N hf) (rad_int N hg) measurableSet_Ioo
  exact fun r hr => mul_le_mul_of_nonneg_left (he r hr)
    (pow_nonneg (band_pos (inner_band hr)).le _)

lemma cont_deriv (hf : Profile f) : ContinuousOn (deriv f) band :=
  fun _ hr => (hf.diff' hr).continuousAt.continuousWithinAt

lemma rad_norm_bound (N : ℕ) (hf : ContinuousOn f band) (he : ∀ r ∈ interiorR, |f r| ≤ a) :
    |radialInt N f| ≤ a * radialInt N 1 := by
  rw [unshift,unshift,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on (rad_int N hf).abs
    ((rad_int N (f := 1) continuousOn_const).const_mul a) measurableSet_Ioo ?_)
  intro r hr
  have hp := pow_nonneg (band_pos (inner_band hr)).le (N-1)
  rw [abs_mul,abs_of_nonneg hp,Pi.one_apply,mul_one,mul_comm a]
  exact mul_le_mul_of_nonneg_left (he r hr) hp


end Corner.RadialGround
