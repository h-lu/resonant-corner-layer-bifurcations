module
public import Resonant.FibreTrial.Canonical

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

lemma selected (A₀ : AxialRange v δ Γ V₁ P₀ 𝓜 b₁ ε) (hu : Tame R 𝓜 U₁) :
    ∀ᶠ i in R.l, Raised δ Γ P₀ 𝓜 ε (R.h i) (U₁ i)
      (getField δ Γ P₀ 𝓜 ε (R.h i) (U₁ i)) :=
  ((R.down.eventually A₀.ready).and hu.real).mono fun _ h => raised h.1 h.2

lemma bounded (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (A₀ : AxialRange v A.d Γ₀ V₁ P₀ 𝓜 β₀.field ε) (hu : Tame R 𝓜 U₁) :
    Size R false (domain ha) (fun i => lift ha Γ₀ P₀ 𝓜 ε (R.h i) (U₁ i)) :=
  cost hp ha ((selected A₀ hu).mono fun _ h => h.cutoff.1)
    (LiftError.axial_global A₀ hu (selected A₀ hu) 0)

lemma scalar {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {y : ι → Z}
    (hc : Cost R b₀ ℓ) (hy : Cost R false y) : Cost R b₀ (fun i => ℓ i • y i) :=
  Cost.of_le (Rate.prod hy hc (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => ((norm_smul ..).trans (mul_comm ..)).le)

lemma plus_error {p u w : ι → X B} (hc : Size R true B p) (hl : Cost R true ℓ)
    (hw : Size R false B w) :
    Size R true B (fun i => p i + u i + ℓ i • w i - u i) :=
  ((show Cost R true p from hc).add (scalar hl hw)).congr
    (Eventually.of_forall fun _ => by abel)

lemma action (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (A₀ : AxialRange v A.d Γ₀ (background k j Y) P₀ 𝓜 β₀.field ε)
    (H : PacketBounds.Control v 𝓜 S)
    (hm : FibreAtlas.Mild A.d (background k j Y))
    (ht : Prepared (rotations ha) (sectionRef k j Y) R)
    (hu : Tame R 𝓜 U₁) (hv : Tame R 𝓜 U₂) (hl : Cost R true ℓ)
    (hr : ∀ᶠ i in R.l, PacketGap.Residual v 𝓜 (R.h i) (ℓ i) (U₁ i) (U₂ i)) :
    let T := fun i => lift ha Γ₀ P₀ 𝓜 ε (R.h i)
    ∃ q : ι → X (domain ha), Size R true (domain ha) (fun i => q i - T i (U₂ i)) ∧
      ∀ᶠ i in R.l, Acts (R.h i) (ref (domain ha) (sectionRef k j Y) (R.h i)) (T i (U₁ i))
        ((weightUp hp ha β₀).density * q i) := by
  intro T
  have hf := selected A₀ hu
  have hg := selected A₀ hv
  have he := LiftError.axial_global_error hm A₀ H.scale hu hv (Approx.zero hl).left hf hg hr
  let f := fun i => getField A.d Γ₀ P₀ 𝓜 ε (R.h i)
  let p := fun i => turned ha (LiftError.error A.d (background k j Y) β₀.field
    (R.h i) (ℓ i) (f i (U₁ i)) (f i (U₂ i)))
  refine ⟨fun i => p i + T i (U₂ i) + ℓ i • T i (U₁ i),plus_error
    (cost hp ha he.1 he.2) hl (bounded hp ha A₀ hu),?_⟩
  filter_upwards [ht.regular,hf,hg,he.1] with i hi h₁ h₂ h₃
  exact equation hp ha A₀ hi h₁ h₂.cutoff.1 h₃

end Corner.FibreTrial
