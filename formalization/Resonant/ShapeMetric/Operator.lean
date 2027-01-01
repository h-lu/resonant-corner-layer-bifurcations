module
public import Resonant.ShapeMetric.Factors

@[expose] public noncomputable section
namespace Corner.ShapeMetric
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

def ratio (P : Revolution) := width P / speedX P
def area (P : Revolution) := speedX P * width P
def linear (P : Revolution) := diff (ratio P) / area P
def second (P : Revolution) := ratio P / area P
def curvature (P : Revolution) (p : Plane) := meanCurvature (base P p.1) p.2

lemma radial_curvature (hf : TorusFamily P) : Radial P.I (curvature P) := by
  have hv := radial_volume hf
  have h₁ := hv.derivatives 1
  rw [show rd (volumeX P) 1 = fun p => deriv (volumeX P p) from by
    ext p r; simp [rd]] at h₁
  exact quotient h₁ hv (fun _ hp => (mul_pos (nonzero hf hp).2.1 (nonzero hf hp).1).ne')

lemma radial_ratio (hf : TorusFamily P) : Radial P.I (ratio P) :=
  quotient (radial_width hf) (radial_speed hf) fun _ hp => (nonzero hf hp).2.2.ne'

lemma radial_quotient (hf : TorusFamily P) (hF : Radial P.I F) : Radial P.I (F/area P) :=
  quotient hF (product (radial_speed hf) (radial_width hf)) fun _ hp =>
    (mul_pos (nonzero hf hp).2.2 (nonzero hf hp).1).ne'

lemma radial_linear (hf : TorusFamily P) : Radial P.I (linear P) :=
  radial_quotient hf (differentiate (radial_ratio hf))

lemma radial_second (hf : TorusFamily P) : Radial P.I (second P) :=
  radial_quotient hf (radial_ratio hf)

lemma lap (hf : TorusFamily P) (hr : ρ ∈ P.I) (x s : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ f : Line, DifferentiableAt ℝ (deriv f) x →
      parallelLap (base P ρ) (h*s) f x =
        linear P (ρ,x) (h*s) * deriv f x + second P (ρ,x) (h*s) * deriv (deriv f) x := by
  filter_upwards [on_tube (radial_ratio hf) hr x s] with h hh f hd
  let g : Line := fun y => ratio P (ρ,y) (h*s)
  have he : parallelLap (base P ρ) (h*s) f x =
      deriv (g * deriv f) x / area P (ρ,x) (h*s) := by
    unfold parallelLap
    dsimp only
    congr 2
    funext y
    change width P (ρ,y) (h*s) * deriv f y / speedX P (ρ,y) (h*s) =
      (width P (ρ,y) (h*s) / speedX P (ρ,y) (h*s)) * deriv f y
    ring
  rw [he,deriv_mul (c := g) hh hd]
  change _ = deriv g x / area P (ρ,x) (h*s) * deriv f x +
    g x / area P (ρ,x) (h*s) * deriv (deriv f) x
  ring

end Corner.ShapeMetric
