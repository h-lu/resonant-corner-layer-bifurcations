module
public import Resonant.ShapeKinetic.Factors

@[expose] public noncomputable section
namespace Corner.ShapeKinetic
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapeAngle (base)

def zz (P : Revolution) (p : Plane) (r : ℝ) := Band.zz (base P p.1) (r,p.2)
def xx (P : Revolution) (p : Plane) (r : ℝ) := Band.xx (base P p.1) (r,p.2)
def rho : Profile := fun p _ => p.1
def dist : Profile := fun _ r => r
def logZ (P : Revolution) := up (volume P)
def logX (P : Revolution) := ShapeMetric.diff (volume P) - dist * twist P * logZ P

lemma square (hu : Radial I U) : Radial I (U^2) := by
  rw [sq]
  exact ShapeMetric.product hu hu

lemma one_reg (I : Set ℝ) : Radial I 1 :=
  ⟨fun _ _ => contDiffAt_const,fun _ _ _ => rfl⟩

lemma rho_reg (I : Set ℝ) : Radial I rho :=
  ⟨fun _ _ => contDiffAt_fst.fst,fun _ _ _ => rfl⟩

lemma dist_reg (I : Set ℝ) : Radial I dist :=
  ⟨fun _ _ => contDiffAt_snd,fun _ _ _ => rfl⟩

lemma zz_reg (hf : TorusFamily P) : Radial P.I (zz P) := by
  have he : zz P = (width P / radius P)^2 := by funext p r; rfl
  rw [he]
  exact square (ShapeMetric.quotient (width_reg hf) (radius_reg hf)
    fun _ hp => ((ShapeAngle.frame hf hp.1).pos _).ne')

lemma xx_reg (hf : TorusFamily P) : Radial P.I (xx P) := by
  have he : xx P = (rho * width P / (radius P * stretch P))^2 := by funext p r; rfl
  rw [he]
  apply square
  apply ShapeMetric.quotient (ShapeMetric.product (rho_reg _) (width_reg hf))
    (ShapeMetric.product (radius_reg hf) (stretch_reg hf))
  intro p hp
  simp only [Pi.mul_apply,stretch_zero hf hp,mul_one]
  exact ((ShapeAngle.frame hf hp.1).pos _).ne'

lemma logZ_reg (hf : TorusFamily P) : Radial P.I (logZ P) := up_radial (volume_reg hf)
lemma logX_reg (hf : TorusFamily P) : Radial P.I (logX P) :=
  difference (ShapeMetric.differentiate (volume_reg hf))
    (ShapeMetric.product (ShapeMetric.product (dist_reg _) (twist_reg hf)) (logZ_reg hf))

lemma zz_zero (hf : TorusFamily P) : Vanishes P.I (zz P - 1) := by
  intro ρ hr x
  change (width P (ρ,x) 0 / radius P (ρ,x) 0)^2 - 1 = 0
  rw [width_zero,div_self (show radius P (ρ,x) 0 ≠ 0 from ((ShapeAngle.frame hf hr).pos _).ne'),
    one_pow,sub_self]

lemma xx_zero (hf : TorusFamily P) : Vanishes P.I (xx P - rho^2) := by
  intro ρ hr x
  change (ρ * width P (ρ,x) 0 / (radius P (ρ,x) 0 * stretch P (ρ,x) 0))^2 - ρ^2 = 0
  rw [width_zero,stretch_zero hf ⟨hr,trivial⟩,mul_one,
    mul_div_cancel_right₀ ρ (show radius P (ρ,x) 0 ≠ 0 from ((ShapeAngle.frame hf hr).pos _).ne'),
    sub_self]

end Corner.ShapeKinetic
