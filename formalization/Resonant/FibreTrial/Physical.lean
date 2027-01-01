module
public import Resonant.FibreTrial.Trace

@[expose] public noncomputable section
namespace Corner.FibreTrial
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
open PacketLift
variable {V₁ : Family (k+1)} {f₁ f₂ : Field (k+1)}
  {g₁ g₂ g₃ : ι → Field (k+1)} {u₁ u₂ : Packet m₀}
  {U₁ U₂ : ι → Packet m₀} {S : Meridian.Scale}
open PacketBounds


lemma pairing (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r)) (β : Weight A)
    (hf : Smooth A.d.closed f₁) (hg : Smooth A.d.closed f₂) (h : ℝ) :
    norming k j h * (weightUp hp ha β).mass (turned ha f₁) (turned ha f₂) =
      weighted A.d β.field (density (k+1)) h f₁ f₂ := by
  rw [← weighted_real (weightUp hp ha β) (norming k j) h (rep hp hf) (rep hp hg)]
  exact FibreVolume.paired A.ok hp ha β.smooth β.pos
    (fun _ hx => (hf _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (hg _ hx).continuousAt.continuousWithinAt) h

lemma mass (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (A₀ : AxialRange v A.d Γ₀ V₁ P₀ 𝓜 β₀.field ε)
    (H : PacketBounds.Control v 𝓜 S) (hu : Tame R 𝓜 U₁) (hv : Tame R 𝓜 U₂)
    (hf : ∀ᶠ i in R.l, Raised A.d Γ₀ P₀ 𝓜 ε (R.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R.l, Raised A.d Γ₀ P₀ 𝓜 ε (R.h i) (U₂ i) (g₂ i)) :
    Cost R true (fun i => norming k j (R.h i) *
      (weightUp hp ha β₀).mass (turned ha (g₁ i)) (turned ha (g₂ i)) - packetPair (U₁ i) (U₂ i)) := by
  apply (PacketMass.axial_weighted_error H A₀ hu hv (hf.mono fun _ h => h.cutoff)
    (hg.mono fun _ h => h.cutoff)).congr
  filter_upwards [hf,hg] with i hi hj
  rw [pairing hp ha β₀ hi.cutoff.1 hj.cutoff.1]

lemma equation (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (A₀ : AxialRange v A.d Γ₀ (background k j Y) P₀ 𝓜 β₀.field ε)
    (ht : Crossing.At (domain ha) (sectionRef k j Y) h)
    (hf : Raised A.d Γ₀ P₀ 𝓜 ε h u₁ f₁)
    (hg : Smooth A.d.closed f₂)
    (he : Smooth A.d.closed (LiftError.error A.d (background k j Y) β₀.field h b f₁ f₂)) :
    Acts h (ref (domain ha) (sectionRef k j Y) h) (turned ha f₁)
      ((weightUp hp ha β₀).density *
        (turned ha (LiftError.error A.d (background k j Y) β₀.field h b f₁ f₂) +
         turned ha f₂ + b • turned ha f₁)) := by
  refine PacketTrial.acts (β := weightUp hp ha β₀) ht (classical hp A₀ hf)
    (rep hp hf.cutoff.1) (rep hp hg) ?_
  intro x
  rw [← rep hp (ha := ha) he x]
  have hq := projected hp (show _ ∈ (rotated A.d j r).closed from x.2)
  have hl := FibreGauge.linear (d := A.d) (V := sectionValue k j Y)
    (β := β₀.field) (p := f₁) (r := r) ht.pos.ne' (hp _ hq) (hf.smooth.contDiffAt.of_le (by simp))
  change Tphys _ (fun t => sectionValue k j Y t ∘ quotient (k+1) j)
    (β₀.field ∘ quotient (k+1) j) h (FibreGauge.embed j f₁) x - _ - _ = _
  rw [hl]
  simp only [FibreGauge.embed,Function.comp_apply,LiftError.error,FibrePull.background]
  ring

end Corner.FibreTrial
