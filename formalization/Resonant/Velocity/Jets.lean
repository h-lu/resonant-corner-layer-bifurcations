module
public import Resonant.Velocity.Average
public import Resonant.Locality.Read
public import Resonant.Virial.Control

@[expose] public noncomputable section
namespace Corner.Velocity
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
open Compression
variable {U : Family N} {W : Coeff N} {p q c C M A B L : ℝ} {F G : Line}
open Virial Counting
variable {l : ℝ}
structure Jets (d : Data N) (U : Family N) (W : Coeff N) (M h : ℝ) : Prop where
  pos : 0 < M
  value : ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
    |jetError d U W 0 h y s| ≤ M*h*(1+s^2)
  slope : ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
    |deriv (jetError d U W 0 h y) s| ≤ M*h*(1+s^2)

lemma jets (he : Expansion v d D U W) :
    ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Jets d U W M h := by
  obtain ⟨a,ha,h₁⟩ := Locality.expansion0 he 0
  obtain ⟨b,_,h₂⟩ := he.2.2.2 0 0 0 1
  have hp : 0 < max a b := lt_max_of_lt_left ha
  refine ⟨max a b,hp,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with h h₁ h₂ hh
  have hh' : 0 < h := hh
  refine ⟨hp,fun y hy s hs => ?_,fun y hy s hs => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left a b) hh'.le) (by positivity))
    simpa only [Nat.zero_add,pow_one,Real.sq_sqrt (show 0 ≤ 1+s^2 by positivity)]
      using h₁ _ hy _ hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right a b) hh'.le) (by positivity))
  simpa only [covNorm,cov,iteratedDeriv_one,iteratedDeriv_zero,logD,Real.exp_zero,mul_one,
    Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs,Nat.zero_add,pow_one,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+s^2)] using h₂ _ hy _ hs

lemma jet_eq (he : Expansion v d D U W) (hy : y ∈ d.surface) (h s : ℝ) :
    jetError d U W 0 h y s =
      Z d U h (d.atR y (h*s)) - 2 * W₀ v d D y s := by
  simp [jetError,he.1 _ hy]

lemma jet_lower (hd : Geometry d) (hD : Label d D) (he : Expansion v d D U W)
    (hy : y ∈ D) (h : ℝ) :
    jetError d U W 0 h y = fun s => Z d U h (d.atR y (h*s)) -
      2 * (Zoom.root d y ^ 2 * v.lower (Zoom.root d y*s)) := by
  funext s
  rw [jet_eq he (hD.1 hy),Zoom.W_value hd hD (hD.1 hy),ite_eq_left hy,root_sq hd (hD.1 hy)]
  rfl

lemma jet_diff (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (he : Expansion v d D U W) (hy : y ∈ D) (hu : Virial.Regular d U h)
    (hx : d.atR y (h*s) ∈ d.closed) :
    deriv (jetError d U W 0 h y) s =
      h * fderiv ℝ (Z d U h) (d.atR y (h*s)) (d.normal y) -
        2 * (Zoom.root d y ^ 2 * (deriv v.lower (Zoom.root d y*s) * Zoom.root d y)) := by
  have hr : HasDerivAt (fun t => d.atR y (h*t)) (h • d.normal y) s := by
    simpa [Data.atR] using (((hasDerivAt_id' s).const_mul h).smul_const (d.normal y)).const_add y
  have hz := ((hu.space hx).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hr
  have hw := (hv.lower.1.differentiable (by decide) (Zoom.root d y*s)).hasDerivAt.comp s
    ((hasDerivAt_id' s).const_mul (Zoom.root d y))
  rw [jet_lower hd hD he hy]
  simpa only [map_smul,smul_eq_mul,mul_one,Function.comp_def,Pi.sub_def] using
    (hz.sub ((hw.const_mul (Zoom.root d y ^ 2)).const_mul 2)).deriv


end Corner.Velocity
