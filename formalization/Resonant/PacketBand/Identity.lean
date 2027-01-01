module
public import Resonant.PacketBand.Residual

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

open PacketTrace (coeff)

lemma coeff_eq (A : SurfaceSpec.Expansion s) (i : ℕ) (he : EqOn f g B.D) :
    coeff A i f = coeff A i g := by
  refine setIntegral_congr_fun B.measurable fun y hy => ?_
  rw [he hy]

lemma annihilate (A : SurfaceSpec.Expansion s) (i : ℕ) (hf : Smooth B.D f) :
    ContinuousOn (second B.d ρ f + A.val i • f) B.D ∧
    coeff A i (second B.d ρ f + A.val i • f) = 0 := by
  have hs : ContinuousOn (second B.d ρ f) B.D :=
    (Surface.lap_cont B.hd B.label (Surface.c2 hf)).div s.hw (fun _ hy => (s.weight _ hy).ne')
  have ht : ContinuousOn (A.val i • f) B.D := continuousOn_const.smul (Surface.c2 hf).cont
  refine ⟨hs.add ht,?_⟩
  have he : coeff A i (second B.d ρ f) = -(A.val i * coeff A i f) := by
    rw [← by_parts A i hf]
    apply setIntegral_congr_fun B.measurable
    intro y hy
    dsimp only
    rw [second,mul_div_cancel₀ _ (s.weight y hy).ne']
  rw [PacketTrace.add A i hs ht,he,PacketTrace.smul,neg_add_cancel]

lemma coeff_step (A : SurfaceSpec.Expansion s) (i : ℕ)
    (hf : Smooth B.D f) (hg : Smooth B.D g)
    (h₁ : Smooth B.D (first B.d ρ f g)) (h₂ : Smooth B.D (second B.d ρ f))
    (hh : 0 < h) (θ : ℝ)
    (he : ∀ y ∈ B.D, u y = c * (principal B.d ρ g y - h^2*A.val i) * f y) :
    coeff A i (test u g h θ) =
      c * (h * coeff A i (test (first B.d ρ f g) g h (θ+π/2)) +
        h^2 * coeff A i (test (second B.d ρ f) g h θ)) := by
  let p := test f g h θ
  let p₁ := test (first B.d ρ f g) g h (θ+π/2)
  let p₂ := test (second B.d ρ f) g h θ
  have hp₁ : ContinuousOn (h • p₁) B.D :=
    continuousOn_const.smul (Surface.c2 (smooth h₁ hg _ _)).cont
  have hp₂ : ContinuousOn (h^2 • p₂) B.D :=
    continuousOn_const.smul (Surface.c2 (smooth h₂ hg _ _)).cont
  obtain ⟨hc,hz⟩ := annihilate A i (smooth hf hg h θ)
  have ht : EqOn (test u g h θ) (c • ((h • p₁ + h^2 • p₂) -
      h^2 • (second B.d ρ p + A.val i • p))) B.D := by
    intro y hy
    have hp := s.weight y hy
    have hr : h^2 * second B.d ρ p y =
        h * p₁ y + h^2 * p₂ y - principal B.d ρ g y * p y := by
      unfold p
      rw [second,← mul_div_assoc,residual s hf hg hh θ hy,mul_div_cancel_left₀ _ hp.ne']
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
    rw [mul_add (h^2),hr]
    unfold p test
    rw [he _ hy]
    ring
  have hv : ContinuousOn (h^2 • (second B.d ρ p + A.val i • p)) B.D :=
    continuousOn_const.smul hc
  change coeff A i (second B.d ρ p + A.val i • p) = 0 at hz
  rw [coeff_eq A i ht,PacketTrace.smul,PacketTrace.sub A i (hp₁.add hp₂)
    hv,PacketTrace.smul,hz,mul_zero,sub_zero,
    PacketTrace.add A i hp₁ hp₂,PacketTrace.smul,PacketTrace.smul]

end Corner.PacketBand
