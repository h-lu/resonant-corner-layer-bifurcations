module
public import Resonant.FibreDone.Reference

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

theorem assemble {S : Meridian.Scale} {𝒥 : ℝ → Packet m₀ → X B}
    [R₀.l.NeBot] (hd : Decides R₀)
    (H : FibreTrial.Transfer R₀ v 𝓜 G U β c 𝒥)
    (hc : PacketBounds.Control v 𝓜 S)
    (hM : BandRank.Minimum R₀ v 𝓜 K n)
    (hs : BandRank.AxialSufficient v 𝓜)
    (hβ : β.vec ∈ G.fixed) (hr : Prepared G U R₀)
    (hk : Cost R₀ false (fun i => c (R₀.h i)))
    (hl : ∀ᶠ i in R₀.l, ¬ FibreSpectrum.Surplus G β
      (ref B U (R₀.h i)) (R₀.h i) (R₀.h i ^ (K+1)) n)
    (hp : FlatOnSet R₀ (fun _ => B.d.closed) (residual B.d U ∘ R₀.h))
    (hf : ∀ᶠ i in R₀.l, residualIn R₀ B β U i ∈ G.fixed) :
    Corrected R₀ G U := by
  obtain ⟨e,he⟩ := FibreFrame.select hc hM
  obtain ⟨d,hg⟩ := hs R₀ inferInstance hd _ _ (hM.deeper (le_of_lt (lt_add_one K)))
  have hb : FibreInverse.Bounds R₀ G β U (FibreEnergy.read R₀ c) (FibreFrame.lifted 𝒥 e) :=
    ⟨FibreFrame.trial H he hk,hβ,hr,_,hl⟩
  obtain ⟨D,hD⟩ := hb.solver hd
  have ha : FibreEnergy.Bridge R₀ v 𝓜 S (K+1) e G U β c 𝒥 D :=
    ⟨hd,hc,he,H,hD⟩
  exact FibreSolve.correction_exists
    ⟨hD,hd,ha.uniform hg,fun hx => ha.small hg hx,residual_cost hr hp β,hf⟩

end Corner.FibreDone
