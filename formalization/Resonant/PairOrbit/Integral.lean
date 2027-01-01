module
public import Resonant.PairOrbit.Weak

@[expose] public noncomputable section
namespace Corner.PairOrbit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}
open Orbit ContourJets
open Variation (point angles)
open PairContour (form)
variable {t₀ : Param} {D : Param → Op S}

open scoped Real

def Clear (T : Op S) (a r : ℝ) :=
  ∀ θ, (form T ((a:ℂ)+point r θ)).IsInvertible

lemma int (hi : Clear T a r) (e : Meridian.H) : IntegrableOn (integrand T a r e) angles := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro θ hθ
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => integrand T a r e p.2) (0,θ) :=
    (regular (x := (0:ℝ)) (D := fun _ => T) (c := fun _ => a) (r := fun _ => r)
      (u := fun _ => e) (Eventually.of_forall fun _ => contDiffAt_const)
      (Eventually.of_forall fun _ => contDiffAt_const) (Eventually.of_forall fun _ => contDiffAt_const)
      (Eventually.of_forall fun _ => contDiffAt_const) hi θ hθ).self_of_nhds
  exact (hs.comp (f := fun t => (0,t)) θ
    (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt

lemma project_integral (hi : Clear T a r) (e : Meridian.H) :
    ContourJets.project T a r e = (2*π:ℂ)⁻¹ • ∫ θ in angles, J S.A (integrand T a r e θ) := by
  rw [ContourJets.project,map_smul,(J S.A).integral_comp_comm (int hi e)]

lemma equivariant (he : Matches P.T A t₀) (hi : Clear P.T a r)
    (hj : Clear A a r) (e : Meridian.H) :
    action t₀ (ContourJets.project P.T a r e) = ContourJets.project A a r (action t₀ e) := by
  have ht : IntegrableOn (fun θ => J S.A (integrand P.T a r e θ)) angles :=
    (J S.A).integrable_comp (int hi e)
  rw [project_integral hi,project_integral hj,map_smul]
  congr 1
  change (action t₀).toContinuousLinearMap _ = _
  rw [← (action t₀).toContinuousLinearMap.integral_comp_comm ht]
  apply integral_congr_ae
  filter_upwards with θ
  change action t₀ _ = _
  rw [integrand,integrand,map_smul,map_smul,map_smul,covariance he (hi θ) (hj θ)]

end Corner.PairOrbit
