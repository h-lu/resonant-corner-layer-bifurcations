module
public import Resonant.PacketBand.Oscillator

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

def principal (d : Data N) (ρ g : Field N) (y : E N) := ‖grad d g y‖^2 / ρ y

def first (d : Data N) (ρ f g : Field N) (y : E N) :=
  (f y * surfaceLap d g y + 2 * ⟪grad d f y,grad d g y⟫) / ρ y

def second (d : Data N) (ρ f : Field N) (y : E N) := surfaceLap d f y / ρ y

lemma residual (s : DataSet B 1 0 ρ) (hf : Smooth B.D f) (hg : Smooth B.D g)
    (hh : 0 < h) (θ : ℝ) (hy : y ∈ B.D) :
    h^2 * surfaceLap B.d (test f g h θ) y =
      ρ y * (h * test (first B.d ρ f g) g h (θ+π/2) y +
        h^2 * test (second B.d ρ f) g h θ y -
          principal B.d ρ g y * test f g h θ y) := by
  rw [show test f g h θ = f*osc g h θ from rfl,
    lap_mul B.hd B.label hy (Surface.c2 hf) (Surface.c2 (osc_smooth hg h θ)),
    lap_osc B.hd B.label hy hg,grad_osc B.d ((hg _ hy).differentiableAt (by simp)),
    real_inner_smul_right]
  have hp := s.weight _ hy
  simp only [Pi.mul_apply,test,first,principal,second,turn]
  field_simp
  ring

lemma by_parts (A : SurfaceSpec.Expansion s) (i : ℕ) (hf : Smooth B.D f) :
    surfacePair B.D (surfaceLap B.d f) (PacketTrace.mode A i) =
      -(A.val i * PacketTrace.coeff A i f) := by
  obtain ⟨ξ,hξ⟩ := B.read (Surface.c2 hf)
  have he := A.eig i ξ
  rw [← s.symm] at he
  rw [s.integral hξ (PacketTrace.reads A i),form,Surface.parts B.hd B.label
    (Surface.c2 hf) (PacketTrace.reads A i).1] at he
  simp only [one_mul,zero_mul,surfacePair] at he
  rw [← PacketTrace.coeff_id A i hξ]
  rw [A.image] at he
  simp [surfacePair] at he ⊢
  rw [← he,neg_neg]

end Corner.PacketBand
