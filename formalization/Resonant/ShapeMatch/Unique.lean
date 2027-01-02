module
public import Resonant.ShapeMatch.Limits
public import Resonant.Locality.Uniqueness

@[expose] public noncomputable section
namespace Corner.ShapeMatch
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeLap
open ShapeTaylor (trunc trunc_at trunc_next trunc_zero)
variable {W V T : ℝ → Line} {u : Line} {p : Slot}

namespace Step
variable (H : Step v P ρ d g Λ U A S j)
include H

theorem equation (hl : Label d Λ) (hi : torus P ρ g ⊆ Λ) (x φ s : ℝ) :
    iteratedDeriv 2 (difference P ρ g A S j x φ) s =
      2*ShapeODE.lead v P (ρ,x) s * difference P ρ g A S j x φ s := by
  obtain ⟨hr,hz,hm,hq⟩ := model H.placement.family H.placement.inside H.profile j s x
  have h₀ := H.normal s x φ 0
  have h₁ := H.normal s x φ 1
  simp only [iteratedDeriv_zero] at h₀
  simp only [iteratedDeriv_one] at h₁
  have hh : ShapeLimit.Comparison j (actual P ρ d g U s x φ) (predicted P ρ S j s x)
      (ShapeODE.lead v P (ρ,x) s) (difference P ρ g A S j x φ s)
      (iteratedDeriv 2 (difference P ρ g A S j x φ) s) :=
    ⟨H.value hl hi s x φ,hm,h₀,⟨_,h₁⟩,H.normal s x φ 2,H.first s x φ,H.second s x φ,
      H.azimuth s x φ,H.placement.source s x φ j,hq,H.placement.mean s x φ j⟩
  exact ShapeLimit.equation (valid H.placement.family H.placement.inside x s) hh
    (flat H.placement H.ref s x φ j) hr hz

theorem unique (hv : Calibrated v) (hl : Label d Λ) (hi : torus P ρ g ⊆ Λ) (x φ : ℝ) :
    A j (foot P ρ g x φ) = S j (ρ,x) := by
  obtain ⟨h₁,h₂⟩ := Locality.order_bound H.expanded (H.placement.surface x φ) j
  have hp : (ρ,x) ∈ ShapeODE.Sector P.I := ⟨H.placement.inside,trivial⟩
  have hr := (ShapeODE.positive_scale H.placement.family).2 _ hp
  have hb := (H.profile.data j).both.bound
  have h₃ : ContDiff ℝ 2 (S j (ρ,x)) := (hb.reg.slice hp).of_le (by simp)
  have h₄ := hb.growth hp
  let W := ShapeODE.lead v P (ρ,x)
  refine NormalODE.solve_tilt hr hv.lower hv.no_zero (f := Corner.A W (S j (ρ,x)))
    h₁ h₂ (fun s => ?_) h₃ h₄ (fun _ => rfl)
  apply sub_eq_zero.mp
  change Corner.A W (A j (foot P ρ g x φ)) s - Corner.A W (S j (ρ,x)) s = 0
  rw [← A_sub W h₁ h₃]
  change Corner.A W (difference P ρ g A S j x φ) s = 0
  rw [Corner.A,H.equation hl hi,neg_add_cancel]
end Step

theorem identify (hv : Calibrated v) (H : Realization P ρ d g) (hl : Label d Λ)
    (hi : torus P ρ g ⊆ Λ) (hu : Reference v d Λ U) (hA : Expansion v d Λ U A)
    (hs : Profiles v P S) :
    ∀ j x φ, A j (foot P ρ g x φ) = S j (ρ,x) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih => exact Step.unique ⟨H,hu,hA,hs,ih⟩ hv hl hi

end Corner.ShapeMatch
