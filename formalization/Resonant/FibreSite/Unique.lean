module
public import Resonant.FibreSite.Limits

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

namespace Step
variable (H : Step v P ρ d l R U A S j)
include H

theorem equation (hv : Calibrated v) (hj : 1 ≤ l) (x φ s : ℝ) :
    iteratedDeriv 2 (difference P ρ l A S j x φ) s =
      2*ShapeODE.lead v P (ρ,x) s * difference P ρ l A S j x φ s := by
  obtain ⟨hr,hz,hm,hq⟩ := model H.placement.family H.placement.inside H.profile j s x
  have h₀ := H.normal s x φ 0
  have h₁ := H.normal s x φ 1
  simp only [iteratedDeriv_zero] at h₀
  simp only [iteratedDeriv_one] at h₁
  have hh : ShapeLimit.Comparison j (actual P ρ d l (sectionValue 2 l U) s x φ) (predicted P ρ S j s x)
      (ShapeODE.lead v P (ρ,x) s) (difference P ρ l A S j x φ s)
      (iteratedDeriv 2 (difference P ρ l A S j x φ) s) :=
    ⟨H.value s x φ,hm,h₀,⟨_,h₁⟩,H.normal s x φ 2,H.first s x φ,H.second s x φ,
      H.azimuth s x φ,H.placement.source s x φ j,hq,H.placement.mean s x φ j⟩
  have hi := OrbitJet.initial hv H.placement.geom H.placement.half hj H.geom
    (D := d.surface) ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩ H.ref
  exact ShapeLimit.equation (valid H.placement.family H.placement.inside _ x s) hh
    (flat H.placement (hi.1.mono fun _ a => a.2) hi.2 s x φ j) hr hz

theorem unique (hv : Calibrated v) (hj : 1 ≤ l) (x φ : ℝ) :
    A j (lifted P ρ l x φ) = S j (ρ,x) := by
  obtain ⟨h₁,h₂⟩ := Locality.order_bound H.expanded (H.placement.on R x φ) j
  have hp : (ρ,x) ∈ ShapeODE.Sector P.I := ⟨H.placement.inside,trivial⟩
  have hr := (ShapeODE.positive_scale H.placement.family).2 _ hp
  have hb := (H.profile.data j).both.bound
  have h₃ : ContDiff ℝ 2 (S j (ρ,x)) := (hb.reg.slice hp).of_le (by simp)
  have h₄ := hb.growth hp
  let W := ShapeODE.lead v P (ρ,x)
  refine NormalODE.solve_tilt hr hv.lower hv.no_zero (f := Corner.A W (S j (ρ,x)))
    h₁ h₂ (fun s => ?_) h₃ h₄ (fun _ => rfl)
  apply sub_eq_zero.mp
  change Corner.A W (A j (lifted P ρ l x φ)) s - Corner.A W (S j (ρ,x)) s = 0
  rw [← A_sub W h₁ h₃]
  change Corner.A W (difference P ρ l A S j x φ) s = 0
  rw [Corner.A,H.equation hv hj,neg_add_cancel]
end Step

theorem identify (hv : Calibrated v) (H : Site P ρ l d) (hj : 1 ≤ l)
    (ha : Geometry (rotated d l R)) (hu : Reference v (rotated d l R) (complete d l) U)
    (hA : Expansion v (rotated d l R) (complete d l) U A)
    (hs : FibreJet.Profiles v (FibreJet.law H.family H.positive l) S) :
    ∀ j x φ, A j (lifted P ρ l x φ) = S j (ρ,x) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih => exact Step.unique ⟨H,ha,hu,hA,hs,ih⟩ hv hj

end Corner.FibreSite
