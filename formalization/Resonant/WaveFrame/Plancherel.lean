module
public import Resonant.WaveFrame.Linear

@[expose] public noncomputable section
namespace Corner.WaveFrame
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
open WavePhase (Phase Chord linear)
open Virial (divergence)
open Physical (standard)
variable {F : Phase A} {b : Chord n} {u : E n × E n} {k : ℕ} {θ : ℝ}
open WaveDecay (Region root error kernel envelope)
open Real (cos sin)
open scoped Real FourierTransform SchwartzMap
variable {f g : E n → ℝ} {K D : Set (E n)} {R : Region F r}

lemma plancherel (hk : IsCompact K) (hf : ContDiff ℝ ∞ f) (hs : ∀ x ∉ K, f x = 0)
    (hh : 0 < h) :
    Integrable (flat K h f) ∧
      (∫ p, flat K h f p) = (2*π*h)^n * ∫ x in K, (f x)^2 := by
  have hc : HasCompactSupport (fun x => (f x:ℂ)) :=
    hk.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by
        by_contra h
        exact hx (by simp [hs x h])) hk.isClosed)
  let G := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  have he : flat K h f = fun p => ‖𝓕 G ((2*π*h)⁻¹ • p)‖^2 :=
    funext (flat_eq hk hf.continuous.continuousOn hs hh)
  rw [he]
  constructor
  · exact ((𝓕 G).memLp 2 volume).integrable_norm_pow (by norm_num) |>.comp_smul
      (show (2*π*h)⁻¹ ≠ 0 by positivity)
  have ht := Measure.integral_comp_inv_smul_of_nonneg volume (fun p => ‖𝓕 G p‖^2)
    (show 0 ≤ 2*π*h by positivity)
  rw [ht,SchwartzMap.integral_norm_sq_fourier,smul_eq_mul,
    show Module.finrank ℝ (E n) = n by simp [E]]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx]; norm_num)]
  apply congrArg ((2*π*h)^n * ·)
  change (∫ x, ‖(f x:ℂ)‖^2) = _
  simp

end Corner.WaveFrame
