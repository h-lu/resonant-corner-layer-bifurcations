module
public import Resonant.PacketBand.Product

@[expose] public noncomputable section
namespace Corner.PacketBand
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
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real
variable {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] {P : Set X₀}
  {J : Set (E N)} {a₀ b₀ : (X₀ × ℝ) × E N → ℝ} {S : X₀ × E N → ℝ} {z₀ : X₀}

def turn (f : Field N) (h θ : ℝ) (x : E N) := h⁻¹ * osc f h (θ+π/2) x

lemma grad_osc (d : Data N) (hf : DifferentiableAt ℝ f y) (h θ : ℝ) :
    grad d (osc f h θ) y = turn f h θ y • grad d f y := by
  have hh : HasFDerivAt (fun x => f x / h + θ) (h⁻¹ • fderiv ℝ f y) y := by
    simp_rw [div_eq_inv_mul]
    exact (hf.hasFDerivAt.const_smul h⁻¹).add_const _
  have ht := (Real.hasDerivAt_cos _).comp_hasFDerivAt y hh
  apply ext_inner_right ℝ
  intro e
  rw [grad,grad,real_inner_smul_left,tang_inner,tang_inner]
  erw [ht.fderiv]
  rw [turn,osc,← add_assoc,Real.cos_add_pi_div_two]
  simp only [smul_apply,smul_eq_mul]
  ring

lemma grad_turn (d : Data N) (hf : Smooth D f) (hy : y ∈ D) (h θ : ℝ) :
    grad d (turn f h θ) y = (-(h⁻¹)^2 * osc f h θ y) • grad d f y := by
  have hd := (hf _ hy).differentiableAt (by simp)
  let g := osc f h (θ+π/2)
  have h₁ := (osc_smooth hf h (θ+π/2) y hy).differentiableAt (by simp)
  have he : grad d (turn f h θ) y = h⁻¹ • grad d g y := by
    apply ext_inner_right ℝ
    intro e
    rw [grad,grad,real_inner_smul_left,tang_inner,tang_inner]
    erw [(h₁.hasFDerivAt.const_smul h⁻¹).fderiv]
    rfl
  rw [he,grad_osc d hd,smul_smul]
  congr 1
  rw [turn,osc,← add_assoc,Real.cos_add_pi_div_two,← add_assoc,Real.sin_add_pi_div_two,osc]
  ring

lemma lap_osc (hd : Geometry d) (hl : Label d D) (hy : y ∈ D)
    (hf : Smooth D f) (h θ : ℝ) :
    surfaceLap d (osc f h θ) y = turn f h θ y * surfaceLap d f y +
      (-(h⁻¹)^2 * osc f h θ y) * ‖grad d f y‖^2 := by
  obtain ⟨T⟩ := Outside.collar hd
  have hp := hl.1 hy
  have hu : Tendsto T.π (𝓝 y) (𝓝 y) := by
    simpa only [(T.base hd hp).2] using (T.reg_base hd hp).2.continuousAt.tendsto
  have he : (grad d (osc f h θ) ∘ T.π) =ᶠ[𝓝 y] ((turn f h θ • grad d f) ∘ T.π) := by
    filter_upwards [hu.eventually ((Surface.c2 hf _ hy).eventually (by decide))] with u hr
    exact grad_osc d (hr.differentiableAt (by decide)) _ _
  have hr : divergence (grad d (osc f h θ) ∘ T.π) y =
      divergence ((turn f h θ • grad d f) ∘ T.π) y := by rw [divergence,he.fderiv_eq]; rfl
  have ht : C2 D (turn f h θ) := fun x hx => contDiffAt_const.mul
    (Surface.c2 (osc_smooth hf h _) x hx)
  rw [← Surface.trace_grad hd hp (Surface.c2 (osc_smooth hf h θ) _ hy) T,hr,
    Surface.product hd hl T hy (Surface.c2 hf) ht,grad_turn d hf hy,real_inner_smul_left,
    real_inner_self_eq_norm_sq]

end Corner.PacketBand
