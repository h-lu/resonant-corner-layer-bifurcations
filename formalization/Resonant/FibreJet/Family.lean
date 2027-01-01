module
public import Resonant.FibreJet.Compare
public import Resonant.FibreShape.Good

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
variable {L : Drift P}

theorem full (hv : Calibrated v) (hf : TorusFamily P) (hp : Positive P) (l : ℕ) :
    ∃ S, Profiles v (law hf hp l) S ∧
      Full P.I {ρ | FibreShape.Good v P (corrected S (gauge P l)) l ρ} := by
  obtain ⟨S,hS⟩ := profiles (law hf hp l) hv hf
  exact ⟨S,hS,FibreShape.full hv hf hp (hS.adjust hv hf (reg_gauge hf hp l)) l⟩

end Corner.FibreJet
