module
public import Resonant.FibreDone.Regime

@[expose] public noncomputable section
namespace Corner.FibreDone
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u V₀ w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction Away LogBounds OrbitJet
variable {ι : Type} {R : Regime ι} {V : Family N} {v : Normal}
  {D : Set (E N)} {δ : Data (k+1)} {Γ : Set (E (k+1))}
  {Y : Family (k+1+j)} {R₀ : Regime ℝ} {ℓ : ι → ℝ} {L K : ℝ}
  {G : Symmetries B} {F : ι → Field N} {W : ι → X B}
open Isolate Locality
open DirectTransfer (embed density_jets constant_rate)
open FibreVolume (norming)
open FibreBase Mixed
open Rotation (ray section_eq)
open FibreGauge (gain gain_smooth)
variable {d : Data N} {d' : Data m} {Φ : E m → E N}
  {T : ι → Field (k+1+j)} {Z₀ : ι → Field (k+1)}
  {A : Base (k+1)} {b₀ : Bool}
variable {Y₀ : Field (k+1+j)}
  {b₁ : Field (k+1)} {a₁ : E (k+1)} {x₁ : E (k+1+j)}
open FibreSpectrum (FamilyOf)
open LogMask (Localized)
open TubeChart FibrePull Coverage FibreSpectrum
variable {hp : HalfSpace A.d} {ha : Geometry (rotated A.d j r)} {β₀ : Weight A}
  {Γ₀ : Set (E (k+1))} {m₀ : ℕ} {P₀ : Feet (k+1) m₀} {𝓜 : Fin m₀ → Cylinder}
open FibreSolve (Corrected)
open FibreScale (residualIn)
open SlowScale (Decides)
variable {A₁ : ι → X B} {c₁ : Field N}


theorem solver (hv : Calibrated v) (hj : 1 ≤ j) (k : ℕ) : FibreSite.Solver v k j := by
  intro d hd hp r ha D hD _ Y hu W hw H K
  let R : Regime ℝ := ⟨𝓝[>] 0,id,tendsto_id⟩
  apply SlowScale.test (R := R)
  intro l hl
  let T := SlowScale.refineAt R hl
  have hn : T.l.NeBot := l.neBot
  exact along (A := ⟨d,hd⟩) hv hp hj ha hD hu (warp := W) hw H T (SlowScale.decides hl) K

end Corner.FibreDone
