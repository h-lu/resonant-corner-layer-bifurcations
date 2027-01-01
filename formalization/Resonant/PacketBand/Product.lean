module
public import Resonant.PacketBand.Lipschitz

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

lemma add_div (hx : DifferentiableAt ℝ X y) (hy : DifferentiableAt ℝ Y y) :
    divergence (X+Y) y = divergence X y + divergence Y y := by
  simp only [divergence,fderiv_add hx hy,add_apply,PiLp.add_apply,
    Finset.sum_add_distrib]

lemma trace_reg (hd : Geometry d) (T : Collar d) (hy : y ∈ D) (hl : Label d D)
    (hf : C2 D f) (hg : C2 D g) :
    DifferentiableAt ℝ ((f • grad d g) ∘ T.π) y := by
  have hp := hl.1 hy
  refine DifferentiableAt.comp y ?_ ((T.reg_base hd hp).2.differentiableAt one_ne_zero)
  rw [(T.base hd hp).2]
  exact ((hf _ hy).differentiableAt (by decide)).smul
    ((Surface.grad_reg hd hp (hg _ hy)).differentiableAt one_ne_zero)

lemma lap_mul (hd : Geometry d) (hl : Label d D) (hy : y ∈ D) (hf : C2 D f) (hg : C2 D g) :
    surfaceLap d (f*g) y = f y * surfaceLap d g y + g y * surfaceLap d f y +
      2*⟪grad d f y,grad d g y⟫ := by
  obtain ⟨T⟩ := Outside.collar hd
  have hp := hl.1 hy
  have hu : Tendsto T.π (𝓝 y) (𝓝 y) := by
    simpa only [(T.base hd hp).2] using (T.reg_base hd hp).2.continuousAt.tendsto
  have he : (grad d (f*g) ∘ T.π) =ᶠ[𝓝 y]
      ((f • grad d g) ∘ T.π) + ((g • grad d f) ∘ T.π) := by
    filter_upwards [hu.eventually ((hf _ hy).eventually (by decide)),
      hu.eventually ((hg _ hy).eventually (by decide))] with u h₁ h₂
    exact SliceForm.tang_mul d (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide))
  have hr : divergence (grad d (f*g) ∘ T.π) y = divergence
      (((f • grad d g) ∘ T.π) + ((g • grad d f) ∘ T.π)) y := by
    rw [divergence,he.fderiv_eq]; rfl
  rw [← Surface.trace_grad hd hp (show ContDiffAt ℝ 2 (f*g) y from (hf _ hy).mul (hg _ hy)) T,
    hr,add_div (trace_reg hd T hy hl hf hg) (trace_reg hd T hy hl hg hf),
    Surface.product hd hl T hy hg hf,Surface.product hd hl T hy hf hg,real_inner_comm (grad d f y)]
  ring

end Corner.PacketBand
