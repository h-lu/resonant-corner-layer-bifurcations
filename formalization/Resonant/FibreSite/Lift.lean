module
public import Resonant.FibreSite.Model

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

def lifted (P : Revolution) (ρ : ℝ) (l : ℕ) (x φ : ℝ) :=
  ray (Rotation.pole l) (foot P ρ place x φ)

abbrev complete (d : Data 3) (l : ℕ) := quotient 3 l ⁻¹' d.surface

namespace Site
variable (H : Site P ρ l d)
include H

lemma below (x φ : ℝ) : quotient 3 l (lifted P ρ l x φ) = foot P ρ place x φ :=
  section_eq (Rotation.pole_norm l) (H.half _ (H.surface x φ).1).le

lemma above (x φ : ℝ) : lifted P ρ l x φ ∈ complete d l := by
  rw [complete,mem_preimage,H.below]
  exact H.surface x φ

lemma on (R x φ : ℝ) : lifted P ρ l x φ ∈ (rotated d l R).surface := by
  rw [Rotation.surface H.half]
  exact H.above x φ

lemma smooth : ContDiff ℝ ∞ (Function.uncurry (lifted P ρ l)) :=
  (Rotation.ray (k := 2) (Rotation.pole l)).contDiff.comp H.chart.smooth

lemma meridian (R φ : ℝ) : ShapeTrace.Curve (rotated d l R) (fun x => lifted P ρ l x φ) :=
  ⟨H.smooth.comp (f := fun x => (x,φ)) (contDiff_id.prodMk contDiff_const),fun _ => H.on R _ _⟩

lemma circle (R x : ℝ) : ShapeTrace.Curve (rotated d l R) (lifted P ρ l x) :=
  ⟨H.smooth.comp (f := fun t => (x,t)) (contDiff_const.prodMk contDiff_id),H.on R x⟩

lemma label (R : ℝ) : Label (rotated d l R) (complete d l) := by
  change Label _ (quotient 3 l ⁻¹' d.surface)
  rw [← Rotation.surface H.half l R]
  exact ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩

lemma lead (ha : Geometry (rotated d l R)) (v : Normal) (x φ : ℝ) :
    W₀ v (rotated d l R) (complete d l) (lifted P ρ l x φ) = ShapeODE.lead v P (ρ,x) := by
  have hD : Label (plain d) (torus (bare P) ρ place) := H.chart.label
  have hb : quotient 3 l (lifted P ρ l x φ) ∈ d.closed := by
    rw [H.below]
    exact (H.surface x φ).1
  apply Eq.trans _ (H.chart.eq_lower hD Subset.rfl v x φ)
  rw [Zoom.W_value ha (H.label R) (H.on R x φ),ite_eq_left (H.above x φ),
    Rotation.kappa H.geom H.half hb,H.below,Zoom.W_value H.chart.geom hD
      (H.chart.surface x φ),ite_eq_left (H.chart.mem x φ)]
  rfl

lemma section_at (R : ℝ) (U : Family (3+l)) (h s x φ : ℝ)
    (hm : d.atR (foot P ρ place x φ) (h*s) ∈ d.closed) :
    Locality.stateAt (rotated d l R) U h
      ((rotated d l R).atR (lifted P ρ l x φ) (h*s)) =
      values P ρ d place (sectionValue 2 l U) h s x φ := by
  rw [lifted,Rotation.atR H.geom H.half (Rotation.pole_norm l) (H.surface x φ).1]
  simp only [Locality.stateAt,values,sample,sectionValue,rotated,Function.comp_apply,
    section_eq (Rotation.pole_norm l) (H.half _ hm).le]

end Site

end Corner.FibreSite
