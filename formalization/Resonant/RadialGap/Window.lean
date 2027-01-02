module
public import Resonant.RadialGap.Form
public import Resonant.NormalGap.Coercive
public import Resonant.Shell.Seed

@[expose] public noncomputable section
namespace Corner.RadialGap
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
open RadialGround
variable {δ ε M C : ℝ} {κ : Line → ℝ}
open Compression
variable {δ' : ℝ}

def shiftedLine (f : Line) : Line := fun t => f (1+t)

lemma window_sub (N : ℕ) : window (shell N) ⊆ spanR := by
  change Icc (-(1/5):ℝ) (1/5) ⊆ Ioo (-(1/2)) (1/2)
  rintro t ⟨ht,hu⟩
  exact ⟨by linarith,by linarith⟩

lemma shifted_deriv (f : Line) (t : ℝ) :
    deriv (shiftedLine f) t = deriv f (1+t) := by
  exact deriv_comp_const_add _ _ _

lemma local_shift (N : ℕ) (hf : Profile f) : NormalGap.Local (shell N) (shiftedLine f) := by
  intro t ht
  exact ((hf.reg _ (inner_band (shifted (window_sub N ht)))).of_le (by decide :
    (1:ℕ∞ω) ≤ 2)).comp t (contDiffAt_const.add contDiffAt_id)

def test (v : Normal) (χ : Line) (h : ℝ) (w : E N) (f : Line) :=
  ∫ t in window (shell N), shape v (shell N) χ h w t *
    NormalGap.halfJac (shell N) w t * shiftedLine f t

lemma test_linear (hv : Calibrated v) (hc : Cut χ (shell N).r₀) (h : ℝ) (w : E N)
    (hf : Profile f) (hg : Profile g) (a : ℝ) :
    test v χ h w (g-a • f) = test v χ h w g - a * test v χ h w f := by
  have hi (u) (hu : Profile u) : IntegrableOn (fun t => shape v (shell N) χ h w t *
      NormalGap.halfJac (shell N) w t * shiftedLine u t) (window (shell N)) := NormalGap.win_int (d := shell N)
    (((shape_cont (h := h) (y := w) hv hc).mul (NormalGap.half_cont (shell N) w)).continuousOn.mul
      (local_shift N hu).cont)
  rw [test,test,test,← integral_const_mul,← integral_sub (hi _ hg) ((hi _ hf).const_mul a)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  simp only [shiftedLine,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma Z_eq (hV : radialPotential (R h) h V₀) (hw : w ∈ sphere N) (ht : t ∈ spanR) :
    Z (shell N) R h ((shell N).atR w t) = V₀ (1+t) := by
  have hr := inner_band (shifted ht)
  rw [atR hw,Z,show (shell N).p = 0 from rfl,Pi.zero_apply,sub_zero,
    hV _ (scale_closed hw hr),scale_norm hw hr]


end Corner.RadialGap
