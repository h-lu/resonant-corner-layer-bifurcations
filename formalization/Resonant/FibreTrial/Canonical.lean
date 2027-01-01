module
public import Resonant.FibreTrial.Square
public import Resonant.FibreMultiplier.Control
public import Resonant.PacketTests.Linear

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

def getField (d : Data N) (D : Set (E N)) (P₀ : Feet N m₀) (M : Fin m₀ → Cylinder)
    (ε h : ℝ) (p : Packet m₀) : Field N :=
  if H : ∃ f, Raised d D P₀ M ε h p f then H.choose else 0

lemma raised (H : AxialReady v δ Γ V₁ P₀ 𝓜 b₁ ε h) (hu : RealPacket 𝓜 u₁) :
    Raised δ Γ P₀ 𝓜 ε h u₁ (getField δ Γ P₀ 𝓜 ε h u₁) := by
  rw [getField,dif_pos (axial_raise H hu)]
  exact (axial_raise H hu).choose_spec

abbrev lift (ha : Geometry (rotated δ j r)) (Γ : Set (E (k+1)))
    (P₀ : Feet (k+1) m₀) (𝓜 : Fin m₀ → Cylinder) (ε h : ℝ) (u : Packet m₀) :=
  turned ha (getField δ Γ P₀ 𝓜 ε h u)

lemma realize (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (H : AxialReady v A.d Γ₀ V₁ P₀ 𝓜 β₀.field ε h) (hu : RealPacket 𝓜 u₁)
    (hf : CutoffLift A.d Γ₀ P₀ 𝓜 h u₁ f₁) :
    Reduce.Realizes (domain ha) (FibreGauge.embed j f₁) (lift ha Γ₀ P₀ 𝓜 ε h u₁) := by
  have hg := (raised H hu).cutoff
  intro x
  rw [← rep hp (ha := ha) hg.1 x]
  exact congrArg (gain j (quotient (k+1) j x) * ·)
    (cutoff_unique hf hg H.pieces (projected hp (show _ ∈ (rotated A.d j r).closed from x.2)))

lemma zero (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (H : AxialReady v A.d Γ₀ V₁ P₀ 𝓜 β₀.field ε h) :
    lift ha Γ₀ P₀ 𝓜 ε h 0 = 0 := by
  have hz := PacketTrial.zero A Γ₀ P₀ 𝓜 ε h
  ext x
  rw [← realize hp ha H hz.real hz.cutoff x]
  simp [FibreGauge.embed]

lemma sub (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (H : AxialReady v A.d Γ₀ V₁ P₀ 𝓜 β₀.field ε h) (hu : RealPacket 𝓜 u₁)
    (hv : RealPacket 𝓜 u₂) (hs : RealPacket 𝓜 (u₁-u₂)) :
    lift ha Γ₀ P₀ 𝓜 ε h (u₁-u₂) =
      lift ha Γ₀ P₀ 𝓜 ε h u₁ - lift ha Γ₀ P₀ 𝓜 ε h u₂ := by
  have hf := (raised H hu).cutoff
  have hg := (raised H hv).cutoff
  ext x
  rw [← realize hp ha H hs (SquareLift.sub_cutoff hu hv hf hg) x,
    ← ((realize hp ha H hu hf).sub (realize hp ha H hv hg)) x]
  exact mul_sub ..

lemma combine (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (H : AxialReady v A.d Γ₀ V₁ P₀ 𝓜 β₀.field ε h) (he : ∀ i, RealPacket 𝓜 (e i))
    (x : E n) : lift ha Γ₀ P₀ 𝓜 ε h (packetSum e x) =
      ∑ i, x i • lift ha Γ₀ P₀ 𝓜 ε h (e i) := by
  have hf := fun i => (raised H (he i)).cutoff
  ext y
  rw [← realize hp ha H (Packets.combination he x) (FrameMatch.synth_lift (B := A) he hf x) y]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    fun i => (realize hp ha H (he i) (hf i) y).symm,FibreGauge.embed,Function.comp_apply,
    synth,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end Corner.FibreTrial
