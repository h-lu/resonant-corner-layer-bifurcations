module
public import Resonant.FibreAtlas.Dimension

@[expose] public noncomputable section
namespace Corner.FibreAtlas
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

def Mild (d : Data N) (U : Family N) :=
  ∀ {ι : Type} (R : Regime ι) (y : ι → E N), (∀ᶠ i in R.l, y i ∈ d.closed) →
    Mixed.Path R y false 0 (fun i => Z d U (R.h i))

lemma mild (hv : Calibrated v) (hd : Geometry δ) (hpos : HalfSpace δ) (hj : 1 ≤ j)
    (ha : Geometry (rotated δ j r)) (hD : Label δ Γ)
    (hu : Reference v (rotated δ j r) (quotient (k+1) j ⁻¹' Γ) Y) :
    Mild δ (background k j Y) := by
  intro ι R y hy
  have hz := hy.mono fun i hi => enters hpos hi j r
  have hh := JetPull.timed_path (B := domain ha) hv (Rotation.preimage_label hpos hj hD r) hu
    (σ := fun _ => 0) (R := R) tendsto_const_nhds hz 0
  let T : E (k+1) →L[ℝ] ℝ × E (k+1+j) :=
    (0 : E (k+1) →L[ℝ] ℝ).prod (ray (Rotation.pole j))
  have ht := Run.pre (f := JetPull.timed _ Y R) (σ := y) T hh
  have he := JetPull.compact hd.compact (f := FibreGauge.extra j)
    (fun _ hx => FibreGauge.extra_smooth j (hpos _ hx)) hy 0
  refine (ht.add ((Run.fixed (Cost.pow R 2)).mul he)).congr ?_
  filter_upwards [hy,R.pos] with i hi hp
  filter_upwards [(Rotation.tau_smooth k).continuous.continuousAt.eventually
    (lt_mem_nhds (hpos _ hi))] with a hy'
  change Z δ (FibreGauge.corrected j (sectionValue k j Y)) (R.h i) a =
    Z (rotated δ j r) Y (timeH (R.h i) 0) (ray (Rotation.pole j) a) + R.h i^2 * _
  rw [FibreGauge.potential hp.ne',Isolate.time_zero]
  simp only [Z,sectionValue,rotated,Function.comp_apply,
    section_eq (Rotation.pole_norm j) (le_of_lt hy')]

end Corner.FibreAtlas
