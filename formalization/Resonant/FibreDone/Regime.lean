module
public import Resonant.FibreDone.Assemble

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


set_option linter.concreteInstances false
variable [warp : FibreGauge.Warp]

lemma along (hv : Calibrated v) (hp : HalfSpace A.d) (hj : 1 ≤ j)
    (ha : Geometry (rotated A.d j r)) (hD : Label A.d Γ₀)
    (hu : Reference v (rotated A.d j r) (quotient (k+1) j ⁻¹' Γ₀) Y)
    (hw : FibreGauge.Agrees j (tau '' Γ₀) warp)
    (H : AxialData v A.d Γ₀ (background k j Y))
    (R₀ : Regime ℝ) [R₀.l.NeBot] (hd : Decides R₀) (L : ℝ) :
    ∀ᶠ i in R₀.l, Rotary.At A.d j r Y (R₀.h i) L := by
  obtain ⟨l,P,M,b,Λ,ψ,hb,hm,hs⟩ := H
  let β : Weight A := ⟨b,hb.weight.1,hb.weight.2.1⟩
  let β' := weightUp hp ha β
  have hA : AxialAssembly v A.d Γ₀ (background k j Y) P M β.field := hb
  obtain ⟨ε,H',hε⟩ := FibreTrial.width hA hw
  obtain ⟨S,hS⟩ := hA.control
  obtain ⟨K,n,hK⟩ := BandRank.minimum hm hd
  obtain ⟨C,hC⟩ := FibreBase.safe hv A.ok hp hj ha hD hu β'
  have hr := FibreBase.prepare hv A.ok hp hj ha hD hu
  have hl := FibreAtlas.limit hA hj hC hr hK
  have ht := FibreTrial.transfer hp ha H' hS hε
    (FibreAtlas.mild hv A.ok hp hj ha hD hu) (hr R₀)
  have he := assemble hd ht hS hK hs (weight_fixed hp ha β.smooth β.pos) (hr R₀)
    (FibreVolume.norming_cost k j R₀) hl
    (OrbitJet.Retract.residual_flat hv A.ok hp hj ha hD hu R₀) (belongs hp ha (hr R₀) β)
  exact recover ha (hr R₀) he (OrbitJet.Retract.uniform hv A.ok hp hj ha hD hu R₀) L

end Corner.FibreDone
