module
public import Resonant.FibreSite.Agreement
public import Resonant.TubeWeight.Single

@[expose] public noncomputable section
namespace Corner.FibreSite
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit ShapePlace
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {D : Set (E 3)} {V : Family 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ} {A : Coeff (3+l)} {U : Family (3+l)}
    {L : FibreJet.Drift P}
open JetPull (Slot)
variable {X : Slot → E 3} {F G : Slot → ℝ} {p : Slot} {f : Field 3}
open ShapeLap (sample values)
open ShapeMatch (approx predicted)
open ShapeTaylor (trunc trunc_at trunc_next trunc_zero)
open Rotation (ray section_eq)
open OrbitJet (sectionValue)
variable {R : ℝ}
variable {B : ShapeStrip.AxialBlock v P}

lemma Site.image_eq (H : Site P ρ l d) : TubeChart.image (foot P ρ place) = d.surface := by
  rw [H.image]
  exact (ShapePlace.revolve H.family H.inside).image_eq place

lemma Site.whole (H : Site P ρ l d) (hD : Label d D) (hn : D.Nonempty) : D = d.surface := by
  obtain ⟨x,hx⟩ := hn
  have hc : IsConnected d.surface := by
    rw [← H.image_eq]
    exact isConnected_range H.chart.smooth.continuous
  exact Subset.antisymm hD.1
    ((hc.isPreconnected.subset_connectedComponentIn (hD.1 hx) Subset.rfl).trans (hD.2 _ hx))

lemma Site.layout (H : Site P ρ l d) (B : ShapeStrip.AxialBlock v P) :
    Layout d (foot P ρ place) (B.Y ρ) := by
  have hrev := ShapePlace.revolve H.family H.inside
  refine ⟨B.smooth H.inside,H.image_eq.subset,?_,hrev.periodic place,?_,?_,H.chart.tube_smooth,?_⟩
  · intro x φ
    rw [H.gap]
    exact scale_cube (positive_radius H.family H.inside _)
  · intro h
    exact Bool.noConfusion (show true = false from h)
  · intro x hx y hy φ hφ θ hθ he
    obtain ⟨rfl,rfl⟩ := hrev.distinct (g := place) hx hy hφ hθ he
    exact ⟨rfl,fun _ => rfl⟩
  · have he : tube d (foot P ρ place) = sweep (base P ρ) place := H.chart.tube_eq
    rw [he]
    exact fun _ => sweep_regular hrev place

lemma Site.heights (H : Site P ρ l d) : tau '' d.surface ⊆ FibreShape.heights P ρ := by
  rw [H.image]
  rintro _ ⟨_,⟨t,φ,rfl⟩,rfl⟩
  refine ⟨t,?_⟩
  rw [← Rotation.heightL_apply (k := 2)]
  change P.γ ρ t 1 = P.γ ρ t 1 + 0 * P.normal ρ t 1
  ring

lemma sector (hv : Calibrated v) (H : Site P ρ l d) (hj : 1 ≤ l)
    (ha : Geometry (rotated d l R)) (hu : Reference v (rotated d l R) (complete d l) U)
    (hs : FibreJet.Profiles v (FibreJet.law H.family H.positive l) S)
    (hb : B.profile = FibreJet.corrected S (FibreJet.gauge P l)) (hr : ρ ∈ B.K) :
    AxialSector v d d.surface (FibreGauge.corrected l (sectionValue 2 l U))
      (foot P ρ place) (B.Y ρ) := by
  refine ⟨H.layout B,?_,H.image_eq.subset,?_,agreement hv H hj ha hu hs hb hr,
    B.bound hr,fun R => B.jets hr R⟩
  · rw [H.image_eq]
    exact TubeWeight.all_label d
  intro x φ t
  exact (Rotation.heightL_apply (chartMap P ρ d (t,x,φ))).symm.trans (H.height (t,x,φ))

end Corner.FibreSite
