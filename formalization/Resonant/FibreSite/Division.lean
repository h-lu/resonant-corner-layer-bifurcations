module
public import Resonant.FibreSite.Lift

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

structure Step (v : Normal) (P : Revolution) (ρ : ℝ) (d : Data 3) (l : ℕ) (R : ℝ)
    (U : Family (3+l)) (A : Coeff (3+l)) (S : ℕ → ShapeODE.Profile) (j : ℕ) : Prop where
  placement : Site P ρ l d
  geom : Geometry (rotated d l R)
  ref : Reference v (rotated d l R) (complete d l) U
  expanded : Expansion v (rotated d l R) (complete d l) U A
  profile : FibreJet.Profiles v (FibreJet.law placement.family placement.positive l) S
  lower : ∀ i < j, ∀ x φ, A i (lifted P ρ l x φ) = S i (ρ,x)

def difference (P : Revolution) (ρ : ℝ) (l : ℕ) (A : Coeff (3+l))
    (S : ℕ → ShapeODE.Profile) (j : ℕ) (x φ : ℝ) := A j (lifted P ρ l x φ) - S j (ρ,x)

namespace Step
variable (H : Step v P ρ d l R U A S j)
include H

lemma divide (h s x φ : ℝ)
    (hm : d.atR (foot P ρ place x φ) (h*s) ∈ d.closed) :
    jetError (rotated d l R) U A j h (lifted P ρ l x φ) s =
    2 * (values P ρ d place (sectionValue 2 l U) h s x φ - approx S j ρ h s x -
      h^j * difference P ρ l A S j x φ s) := by
  have he : (∑ i ∈ Finset.range j, h^i * A i (lifted P ρ l x φ) s) =
      trunc j S (ρ,x) s h := by
    rw [trunc_at]
    exact Finset.sum_congr rfl fun i hi => by rw [H.lower i (Finset.mem_range.mp hi)]
  rw [← H.placement.section_at R U h s x φ hm,jetError,Finset.sum_range_succ,he,approx,trunc_next,difference,Pi.sub_apply,
    Locality.stateAt,Z]
  ring

end Step

end Corner.FibreSite
