module
public import Resonant.ShapeMatch.Division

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

def tested (d : Data 3) (P : Revolution) (ρ : ℝ) (g : Placement) (U : Family 3) (A : Coeff 3)
    (j : ℕ) (ξ : ℝ → Slot) (h t : ℝ) :=
  jetError d U A j h (foot P ρ g (ξ t).2.1 (ξ t).2.2) (ξ t).1

namespace Step
variable (H : Step v P ρ d g Λ U A S j) {ξ : ℝ → Slot}
include H

lemma smooth_profile (hξ : ContDiffAt ℝ ∞ ξ t) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun y => S i (ρ,(ξ y).2.1) (ξ y).1) t :=
  ((H.profile.regular i H.placement.inside (ξ t).1).2 (ξ t).2.1).comp
    (f := fun y => (ρ,(ξ y).1,(ξ y).2.1)) t
    (contDiffAt_const.prodMk (hξ.fst.prodMk hξ.snd.fst))

lemma smooth_approx (hξ : ContDiffAt ℝ ∞ ξ t) (h : ℝ) :
    ContDiffAt ℝ ∞ (fun y => approx S j ρ h (ξ y).1 (ξ y).2.1) t := by
  simp only [approx,trunc_at]
  exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (H.smooth_profile hξ i)

lemma smooth_diff (hξ : ContDiffAt ℝ ∞ ξ t) :
    ContDiffAt ℝ ∞ (fun y => difference P ρ g A S j (ξ y).2.1 (ξ y).2.2 (ξ y).1) t :=
  ((H.expanded.2.1 j _ (H.placement.surface (ξ t).2.1 (ξ t).2.2) (ξ t).1).comp
    (f := fun y => (foot P ρ g (ξ y).2.1 (ξ y).2.2,(ξ y).1)) t
    ((H.placement.smooth.contDiffAt.comp t hξ.snd).prodMk hξ.fst)).sub
    (H.smooth_profile hξ j)

lemma smooth_actual (hξ : ContDiffAt ℝ ∞ ξ t) :
    ∀ᶠ h in small, ContDiffAt ℝ ∞ (fun y =>
      values P ρ d g U h (ξ y).1 (ξ y).2.1 (ξ y).2.2) t := by
  filter_upwards [state H.placement H.ref (ξ t).1 (ξ t).2.1 (ξ t).2.2] with h hh
  exact hh.2.2.comp (f := fun y => tube d (foot P ρ g) (h*(ξ y).1,(ξ y).2)) t
    (H.placement.tube_smooth.contDiffAt.comp t ((contDiffAt_const.mul hξ.fst).prodMk hξ.snd))

lemma along (hξ : ContDiffAt ℝ ∞ ξ t)
    (ht : Limit j (fun h => iteratedDeriv k (tested d P ρ g U A j ξ h) t) 0) :
    Limit j (fun h => iteratedDeriv k (fun y =>
      values P ρ d g U h (ξ y).1 (ξ y).2.1 (ξ y).2.2) t -
      iteratedDeriv k (fun y => approx S j ρ h (ξ y).1 (ξ y).2.1) t)
      (iteratedDeriv k (fun y => difference P ρ g A S j (ξ y).2.1 (ξ y).2.2 (ξ y).1) t) :=
  extract (H.smooth_actual hξ) (H.smooth_approx hξ) (H.smooth_diff hξ)
    (fun h y => H.divide h (ξ y).1 (ξ y).2.1 (ξ y).2.2) ht
end Step

end Corner.ShapeMatch
