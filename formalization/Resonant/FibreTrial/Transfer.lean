module
public import Resonant.FibreTrial.Laws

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
variable {e₀ : ι → Fin n → Packet m₀} {ξ₀ : ι → E n}
  {e : Fin n → Packet m₀} {η₀ : E n}
open JetEnergy

variable {L₀ : ι → Packet m₀ → X B}
set_option linter.concreteInstances false
variable [warp : FibreGauge.Warp]
/-- The physical operations on a tame packet family, with errors measured in the full domain. -/
structure Transfer (R : Regime ι) (v : Normal) (𝓜 : Fin m₀ → Cylinder)
    (G : Symmetries B) (U : Family N) (β : Weight B) (c : Line)
    (T : ι → Packet m₀ → X B) : Prop where
  bounded : ∀ {p}, Tame R 𝓜 p → Cost R false (fun i => T i (p i))
  fixed : ∀ {p}, Tame R 𝓜 p → ∀ᶠ i in R.l, T i (p i) ∈ G.fixed
  mass : ∀ {p q}, Tame R 𝓜 p → Tame R 𝓜 q → Cost R true (fun i =>
    c (R.h i) * β.mass (T i (p i)) (T i (q i)) - packetPair (p i) (q i))
  action : ∀ {p q ℓ}, Tame R 𝓜 p → Tame R 𝓜 q → Cost R true ℓ →
    (∀ᶠ i in R.l, PacketGap.Residual v 𝓜 (R.h i) (ℓ i) (p i) (q i)) →
      ∃ y : ι → X B, Cost R true (fun i => y i - T i (q i)) ∧
        ∀ᶠ i in R.l, Acts (R.h i) (ref B U (R.h i)) (T i (p i)) (β.density * y i)
  zero : ∀ᶠ i in R.l, T i 0 = 0
  sub : ∀ {p q}, Tame R 𝓜 p → Tame R 𝓜 q →
    ∀ᶠ i in R.l, T i (p i - q i) = T i (p i) - T i (q i)
  combine : ∀ {n} {e : ι → Fin n → Packet m₀}, (∀ a, Tame R 𝓜 (fun i => e i a)) →
    ∀ᶠ i in R.l, ∀ x : E n, T i (packetSum (e i) x) = ∑ a, x a • T i (e i a)
  square : ∀ {p}, Tame R 𝓜 p → Cost R true (fun i =>
    T i (axial_packetSquare 𝓜 (R.h i) (p i)) - β.square * T i (p i)^2)

theorem transfer (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (A₀ : AxialRange v A.d Γ₀ (background k j Y) P₀ 𝓜 β₀.field ε)
    (H : PacketBounds.Control v 𝓜 S) (hw : Accurate A.d Γ₀ j ε)
    (hm : FibreAtlas.Mild A.d (background k j Y))
    (ht : Prepared (rotations ha) (sectionRef k j Y) R) :
    Transfer R v 𝓜 (rotations ha) (sectionRef k j Y) (weightUp hp ha β₀)
      (norming k j) (fun i => lift ha Γ₀ P₀ 𝓜 ε (R.h i)) := by
  have hr := R.down.eventually A₀.ready
  refine ⟨fun h => bounded hp ha A₀ h,fun h => (selected A₀ h).mono
      (fun _ h' => invariant hp h'.cutoff.1),fun h h' => mass hp ha A₀ H h h' (selected A₀ h) (selected A₀ h'),
    fun h h' hl hq => action hp ha A₀ H hm ht h h' hl hq,hr.mono fun _ h => zero hp ha h,?_,?_,?_⟩
  · intro p q h h'
    filter_upwards [hr,h.real,h'.real,(h.sub h').real] with i hi hp' hq hs
    exact sub hp ha hi hp' hq hs
  · intro n e he
    filter_upwards [hr,eventually_all.mpr fun a => (he a).real] with i hi h
    exact combine hp ha hi h
  · intro p h
    have hy := H.axial_square h
    exact square hp ha A₀ hw hy (selected A₀ h) (selected A₀ hy)

end Corner.FibreTrial
