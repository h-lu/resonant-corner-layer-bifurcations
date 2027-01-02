module
public import Resonant.CompareLevel.Relations

@[expose] public noncomputable section
namespace Corner.CompareLevel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TubeCost (Ready Params)
open TangentCost (trial)
open RayForm (amplitude)
variable {P : Params} {U : Family N} {τ : Collar B.d}
  {u₁ u₂ : Space B.hd} {k : ℕ}

open Compression NormalGap

lemma amplitude_add (hv : Calibrated v) (hd : Geometry d) (hc : Cut χ d.r₀)
    (hh : 0 < h) (hy : y ∈ d.surface) (hf : ClassicalField d f) (hg : ClassicalField d g) :
    amplitude v d χ h (f+g) y =
      amplitude v d χ h f y + amplitude v d χ h g y := by
  have hk := (shape_cont (y := y) (h := h) hv hc).continuousOn (s := window d)
  have hp := hk.mul ((Tube.jac_cont d y).sqrt.continuousOn)
  have hi := win_int (hp.mul (trace_local hd hy hf).cont)
  have hj := win_int (hp.mul (trace_local hd hy hg).cont)
  simp only [amplitude,compressed_eq hc hh,Compression.coeff,Pi.add_apply,mul_add]
  simp only [Pi.mul_def,trace] at hi hj
  rw [integral_add hi hj,add_div,add_div]

lemma amplitude_smul (v : Normal) (hc : Cut χ d.r₀) (hh : 0 < h)
    (y : E N) (f : Field N) (c : ℝ) :
    amplitude v d χ h (c • f) y = c * amplitude v d χ h f y := by
  simp only [amplitude,compressed_eq hc hh,Compression.coeff,Pi.smul_apply,smul_eq_mul,
    ← mul_div_assoc,← integral_const_mul]
  congr 2
  apply integral_congr_ae
  filter_upwards with r
  ring

def Down (v : Normal) (B : Sheet N) (χ : Line) (h : ℝ) (u : Space B.hd) (ξ : B.space) :=
  ∃ f, Test B u f ∧ ⇑(B.J ξ) =ᵐ[SurfaceSpec.μ B] amplitude v B.d χ h f

lemma compatible_down (v : Normal) (hv : Calibrated v) (B : Sheet N)
    (hc : Cut χ B.d.r₀) (hh : 0 < h) : Compatible (Down v B χ h) := by
  constructor
  · refine ⟨0,Test.zero B,?_⟩
    rw [map_zero]
    refine (Lp.coeFn_zero ..).trans (Eventually.of_forall fun y => ?_)
    simp [amplitude,compressed_eq hc hh,Compression.coeff]
  · rintro u ξ w ζ ⟨f,hu,hξ⟩ ⟨g,hw,hζ⟩
    refine ⟨f+g,hu.add hw,?_⟩
    rw [map_add]
    refine (Lp.coeFn_add ..).trans ((hξ.add hζ).trans ?_)
    filter_upwards [ae_restrict_mem B.measurable] with y hy
    exact (amplitude_add hv B.hd hc hh (B.label.1 hy) hu.1 hw.1).symm
  rintro u ξ ⟨f,hu,hξ⟩ c
  refine ⟨c • f,hu.smul c,?_⟩
  rw [map_smul]
  refine (Lp.coeFn_smul ..).trans ((hξ.fun_comp (c • ·)).trans ?_)
  exact Eventually.of_forall fun y => (amplitude_smul v hc hh y f c).symm

end Corner.CompareLevel
