module
public import Resonant.FibreShape.Height
public import Resonant.ShapeDefect.Profiles

@[expose] public noncomputable section
namespace Corner.FibreJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor
open ShapeMetric (second radial_second)
open ShapeDefect (trunc_congr base_eq drs dxs Prefix qterm pterm q_order p_order)
open FibreShape (height Positive radial_height)
variable {l : ℕ}

/-- Coefficients of radial and meridian first derivatives. -/
structure Drift (P : Revolution) where
  H : Profile
  X : Profile
  regH : Radial P.I H
  regX : Radial P.I X

variable {L : Drift P}

lemma add (h : Radial K F) (k : Radial K G) : Radial K (F+G) :=
  ⟨fun p hp => (h.smooth p hp).add (k.smooth p hp),fun ρ hr x =>
    congrArg₂ (· + ·) (h.periodic ρ hr x) (k.periodic ρ hr x)⟩

def rate (P : Revolution) (l : ℕ) : Profile := (fun _ _ => (l:ℝ)) / height P

lemma reg_rate (hf : TorusFamily P) (hp : Positive P) (l : ℕ) : Radial P.I (rate P l) :=
  ShapeMetric.quotient ⟨fun _ _ => contDiffAt_const,fun _ _ _ => rfl⟩
    (radial_height hf) (fun _ h => (FibreShape.pos hp h).ne')

def law (hf : TorusFamily P) (hp : Positive P) (l : ℕ) : Drift P where
  H := ShapeMetric.curvature P + rate P l * rd (height P) 1
  X := ShapeMetric.linear P + rate P l * ShapeMetric.diff (height P) * second P
  regH := add (ShapeMetric.radial_curvature hf)
    (ShapeMetric.product (reg_rate hf hp l) ((radial_height hf).derivatives 1))
  regX := add (ShapeMetric.radial_linear hf)
    (ShapeMetric.product (ShapeMetric.product (reg_rate hf hp l)
      (ShapeMetric.differentiate (radial_height hf))) (radial_second hf))

lemma normal (P : Revolution) (p : Plane) (r : ℝ) :
    rd (height P) 1 p r = (base P p.1).n p.2 1 := by
  unfold rd height FibreMultiplier.altitude
  simp

end Corner.FibreJet
