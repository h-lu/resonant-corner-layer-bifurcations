module
public import Resonant.FibreSite.Division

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

def tested (d : Data 3) (P : Revolution) (ρ : ℝ) (l : ℕ) (R : ℝ)
    (U : Family (3+l)) (A : Coeff (3+l))
    (j : ℕ) (ξ : ℝ → Slot) (h t : ℝ) :=
  jetError (rotated d l R) U A j h (lifted P ρ l (ξ t).2.1 (ξ t).2.2) (ξ t).1

namespace Step
variable (H : Step v P ρ d l R U A S j) {ξ : ℝ → Slot}
include H

lemma smooth_profile (hξ : ContDiffAt ℝ ∞ ξ t) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun y => S i (ρ,(ξ y).2.1) (ξ y).1) t :=
  ((H.profile.data i).reorder H.placement.inside (ξ t).2.1 (ξ t).1).comp
    (f := fun y => (ρ,(ξ y).1,(ξ y).2.1)) t
    (contDiffAt_const.prodMk (hξ.fst.prodMk hξ.snd.fst))

lemma smooth_approx (hξ : ContDiffAt ℝ ∞ ξ t) (h : ℝ) :
    ContDiffAt ℝ ∞ (fun y => approx S j ρ h (ξ y).1 (ξ y).2.1) t := by
  simp only [approx,trunc_at]
  exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (H.smooth_profile hξ i)

lemma smooth_diff (hξ : ContDiffAt ℝ ∞ ξ t) :
    ContDiffAt ℝ ∞ (fun y => difference P ρ l A S j (ξ y).2.1 (ξ y).2.2 (ξ y).1) t :=
  ((H.expanded.2.1 j _ (H.placement.on R (ξ t).2.1 (ξ t).2.2) (ξ t).1).comp
    (f := fun y => (lifted P ρ l (ξ y).2.1 (ξ y).2.2,(ξ y).1)) t
    ((H.placement.smooth.contDiffAt.comp t hξ.snd).prodMk hξ.fst)).sub
    (H.smooth_profile hξ j)

lemma smooth_actual (hξ : ContDiffAt ℝ ∞ ξ t) :
    ∀ᶠ h in small, ContDiffAt ℝ ∞ (fun y =>
      values P ρ d place (sectionValue 2 l U) h (ξ y).1 (ξ y).2.1 (ξ y).2.2) t := by
  filter_upwards [enters H.placement (ξ t).1 (ξ t).2.1 (ξ t).2.2,Zoom.smoothN H.ref.1]
      with h hm hs
  have hV : Smooth d.closed (sectionValue 2 l U h) := fun a ha =>
    (hs.2 _ (OrbitJet.enters H.placement.half ha l R)).comp a
      (Rotation.ray (k := 2) (Rotation.pole l)).contDiff.contDiffAt
  exact (((hV _ hm).sub (H.placement.geom.mean_smooth _ hm)).div_const h).comp
    (f := fun y => chartMap P ρ d (h*(ξ y).1,(ξ y).2)) t
    (H.placement.chart.tube_smooth.contDiffAt.comp t ((contDiffAt_const.mul hξ.fst).prodMk hξ.snd))

lemma along (hξ : ContDiffAt ℝ ∞ ξ t)
    (ht : Limit j (fun h => iteratedDeriv k (tested d P ρ l R U A j ξ h) t) 0) :
    Limit j (fun h => iteratedDeriv k (fun y =>
      values P ρ d place (sectionValue 2 l U) h (ξ y).1 (ξ y).2.1 (ξ y).2.2) t -
      iteratedDeriv k (fun y => approx S j ρ h (ξ y).1 (ξ y).2.1) t)
      (iteratedDeriv k (fun y => difference P ρ l A S j (ξ y).2.1 (ξ y).2.2 (ξ y).1) t) := by
  refine ShapeMatch.extract (H.smooth_actual hξ) (H.smooth_approx hξ) (H.smooth_diff hξ)
    (fun _ _ => rfl) (ht.congr ?_)
  have hc : Tendsto (fun h => chartMap P ρ d (h*(ξ t).1,(ξ t).2)) small
      (𝓝 (foot P ρ place (ξ t).2.1 (ξ t).2.2)) := by
    have ht' : Tendsto (fun h : ℝ => h) small (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hc' : Continuous (chartMap P ρ d) := H.placement.chart.tube_smooth.continuous
    simpa only [chartMap,tube,Data.atR,zero_mul,zero_smul,add_zero] using!
      (hc'.tendsto _).comp ((ht'.mul_const (ξ t).1).prodMk_nhds (tendsto_const_nhds (x := (ξ t).2)))
  filter_upwards [hc.eventually (H.placement.geom.isOpen.eventually_mem
    (H.placement.geom.surface_subset (H.placement.surface _ _)))] with h hm
  apply EventuallyEq.iteratedDeriv_eq
  have hc' : ContinuousAt (fun y => chartMap P ρ d (h*(ξ y).1,(ξ y).2)) t :=
    H.placement.chart.tube_smooth.continuous.continuousAt.comp
      ((continuousAt_const.mul hξ.continuousAt.fst).prodMk_nhds hξ.continuousAt.snd)
  filter_upwards [hc'.eventually (H.placement.geom.isOpen.eventually_mem hm)] with y hy
  exact H.divide h _ _ _ (subset_closure hy)

end Step

end Corner.FibreSite
