module
public import Resonant.ShellPolar.Volume

@[expose] public noncomputable section
namespace Corner.ShellPolar
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}

def avg (f : Field N) := ∫ x in sphere N, f x ∂area N
def radialInt (N : ℕ) (u : Line) := ∫ t in spanR, (1+t)^(N-1) * u (1+t)
def mass (N : ℕ) := avg (fun _ : E N => 1)

theorem separate (hN : 2 ≤ N) (hf : ContinuousOn f (shell N).closed)
    (w : Line) (q : Field N) (he : ∀ y ∈ sphere N, ∀ t ∈ spanR,
      f ((1+t) • y) = w (1+t) * q y) :
    (∫ x in (shell N).Ω, f x) = radialInt N w * avg q := by
  rw [integral hN hf,avg,← integral_const_mul]
  refine setIntegral_congr_fun measurable fun y hy => ?_
  rw [radialInt,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [jacobian hy,atR hy,he y hy t ht,mul_assoc]

lemma mass_eq : mass N = (area N).real (sphere N) := by
  simp [mass,avg]

lemma volume_eq (hN : 2 ≤ N) : volume.real (shell N).Ω = radialInt N (fun _ => 1) * mass N := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one,mass] using
    separate hN (f := fun _ => 1) continuousOn_const (fun _ => 1) (fun _ => 1)
      (fun _ _ _ _ => (one_mul (1:ℝ)).symm)

lemma mass_pos (hN : 2 ≤ N) : 0 < mass N := by
  have ht : 0 < volume.real (shell N).Ω := ENNReal.toReal_pos
    (ne_of_gt (shell_open.measure_pos volume (connected hN).nonempty))
    ((domain hN).2.1.measure_lt_top (μ := volume)).ne
  rw [volume_eq hN] at ht
  exact lt_of_le_of_ne (by rw [mass_eq]; exact measureReal_nonneg)
    (fun he => by rw [← he,mul_zero] at ht; exact (lt_irrefl _ ht))

end Corner.ShellPolar
