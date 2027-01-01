module
public import Resonant.FibreAtlas.Tests
public import Resonant.BandRank.Gap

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

lemma limit (A₀ : AxialAssembly v A.d Γ₀ (background k j Y) P₀ 𝓜 β₀.field)
    (hj : 1 ≤ j)
    (hs : LogTail.Safe (weightUp hp ha β₀) (sectionRef k j Y) (quotient (k+1) j ⁻¹' Γ₀) L)
    (hr : ∀ S : Regime ℝ, Prepared (rotations ha) (sectionRef k j Y) S)
    (hM : BandRank.Minimum R₀ v 𝓜 K n) :
    ∀ᶠ i in R₀.l, ¬ Surplus (rotations ha) (weightUp hp ha β₀)
      (ref (domain ha) (sectionRef k j Y) (R₀.h i)) (R₀.h i) (R₀.h i ^ (K+1)) n := by
  let B := domain ha
  let D := rotations ha
  let U := sectionRef k j Y
  let β := weightUp hp ha β₀
  let test := fun i => Surplus D β (ref B U (R₀.h i)) (R₀.h i) (R₀.h i ^ (K+1)) n
  let S := under R₀ test
  have hv := (hM.valid hs.pos).filter_mono (below R₀ test)
  have H := hr S
  have hb : β.vec ∈ D.fixed := weight_fixed hp ha β₀.smooth β₀.pos
  have he : ∀ᶠ i in S.l, ∃ l : Fin (n+1) → ℝ, ∃ w y,
      FamilyOf D β U (norming k j) (S.h i) (S.h i ^ (K+1)) l w y := by
    filter_upwards [under_mem R₀ test,S.pos,H.regular,H.fixed] with i hi hh ht hf
    exact fields ht hb hf (Real.rpow_pos_of_pos hh _) (norming_pos _ _ hh) hi
  obtain ⟨l,w,y,hm⟩ := Cluster.eventually_choose he
  have he' : ∀ᶠ i in S.l, FamilyOf D β U (norming k j) (S.h i) L (l i) (w i) (y i) := by
    filter_upwards [hm,hv] with i hi h
    exact ⟨hi.atTime,hi.fixed,hi.rep,hi.reg,fun p => (hi.level p).trans h.2.1.le,hi.mode,hi.gram⟩
  obtain ⟨w₁,w₂,ht⟩ := ExtractWave.axial_transport A₀
    (fun _ h => samples hj A₀.label H hs he' h)
  have hf := ht.dimension (FieldEnergy.systems A₀.calibrated (fun i => (A₀.sector i).model) S)
    hv (hm.mono fun _ hi p => abs_le.mp (hi.level p))
  have hx : ∀ᶠ _i in S.l, False := hf.mono fun _ hh => Nat.not_succ_le_self _ hh
  exact under_iff.mp hx

end Corner.FibreAtlas
