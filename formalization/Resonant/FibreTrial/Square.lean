module
public import Resonant.FibreTrial.Physical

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


lemma Size.congr {a b : ι → X B} (hc : Size R b₀ B a) (he : b =ᶠ[R.l] a) :
    Size R b₀ B b := Cost.congr hc he

set_option linter.concreteInstances false
variable [warp : FibreGauge.Warp]
open SquareLift (axial_difference axial_squares)

lemma accurate (hw : Accurate δ Γ j ε) (hf : Raised δ Γ P₀ 𝓜 ε h u₁ f₁) (x : E (k+1)) :
    warp.g (tau x) * f₁ x ^ 2 = gain j x * f₁ x ^ 2 := by
  by_cases hx : f₁ x = 0
  · simp [hx]
  rw [hw x (hf.support (subset_tsupport _ hx))]

lemma sq_smooth (hs : Smooth A.d.closed f₁) (ht : Smooth A.d.closed f₂) (β : Weight A) :
    Smooth A.d.closed (axial_difference β.field f₁ f₂) := by
  intro x hx
  exact (ht _ hx).sub ((warp.smooth.contDiffAt.comp x
    (Rotation.tau_smooth k).contDiffAt).mul (((β.smooth _ hx).pow 2).mul ((hs _ hx).pow 2)))

lemma sq_exact (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r)) (β : Weight A)
    (hw : Accurate A.d Γ₀ j ε) (hf : Raised A.d Γ₀ P₀ 𝓜 ε h u₁ f₁) (hg : Smooth A.d.closed f₂) :
    turned ha f₂ - (weightUp hp ha β).square * turned ha f₁ ^ 2 =
    turned ha (axial_difference β.field f₁ f₂) := by
  ext x
  have he := (rep hp (ha := ha) hg).sub
    (weight_real (weightUp hp ha β) (power_real (rep hp (ha := ha) hf.cutoff.1) 2))
  rw [← he x,← rep hp (ha := ha) (sq_smooth hf.cutoff.1 hg β) x]
  simp only [Pi.sub_apply,FibreGauge.embed,Function.comp_apply,axial_difference]
  change gain j _ * _ - β.field (quotient (k+1) j x)^2 * _ = _
  have hm := accurate hw hf (quotient (k+1) j x)
  linear_combination gain j (quotient (k+1) j x) * β.field (quotient (k+1) j x)^2 * hm

lemma square (hp : HalfSpace A.d) (ha : Geometry (rotated A.d j r))
    (A₀ : AxialRange v A.d Γ₀ V₁ P₀ 𝓜 β₀.field ε)
    (hw : Accurate A.d Γ₀ j ε) (hv : Tame R 𝓜 (axial_squares R 𝓜 U₁))
    (hf : ∀ᶠ i in R.l, Raised A.d Γ₀ P₀ 𝓜 ε (R.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R.l, Raised A.d Γ₀ P₀ 𝓜 ε (R.h i)
      (axial_squares R 𝓜 U₁ i) (g₂ i)) :
    Size R true (domain ha) (fun i => turned ha (g₂ i) -
      (weightUp hp ha β₀).square * turned ha (g₁ i) ^ 2) := by
  have hs := (hf.and hg).mono fun _ h => sq_smooth h.1.cutoff.1 h.2.cutoff.1 β₀
  have hc := cost hp ha hs (SquareLift.axial_spatial A₀ hv hf hg 0)
  refine Size.congr hc ?_
  filter_upwards [hf,hg] with i hi hj
  exact sq_exact hp ha β₀ hw hi hj.cutoff.1

end Corner.FibreTrial
