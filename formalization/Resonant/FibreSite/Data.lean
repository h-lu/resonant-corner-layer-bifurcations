module
public import Resonant.FibreJet.Family
public import Resonant.ShapeMatch.Unique
public import Resonant.OrbitJet.Reduction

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

abbrev place : Placement := AffineIsometryEquiv.refl ℝ (E 3)

structure Site (P : Revolution) (ρ : ℝ) (l : ℕ) (d : Data 3) : Prop where
  family : TorusFamily P
  positive : FibreShape.Positive P
  inside : ρ ∈ P.I
  geom : Geometry d
  half : HalfSpace d
  image : d.surface = torus P ρ place
  agree : Realizes P ρ place d.q (WeightedLap l d.p)

/-- Forget the source only when invoking results about the chart geometry. -/
def bare (P : Revolution) : Revolution := { P with pjet := fun _ _ _ => 0 }
def plain (d : Data 3) : Data 3 := { d with p := 0 }

namespace Site
variable (H : Site P ρ l d)
include H

lemma chart : Realization (bare P) ρ (plain d) place := by
  obtain ⟨ho,hc,hh,hg,hn,hj,hm⟩ := H.family
  obtain ⟨ha,hb,_,hq,hg',hw⟩ := H.geom
  refine ⟨⟨ho,hc,hh,hg,hn,fun i => ⟨(hj i).1,fun _ _ => ⟨fun _ => rfl,fun _ => contDiffAt_const⟩⟩,
    fun ρ hr => ⟨(hm ρ hr).1,fun t => ⟨((hm ρ hr).2 t).1,((hm ρ hr).2 t).2.1,rfl⟩⟩⟩,
    H.inside,⟨ha,hb,fun _ _ => contDiffAt_const,hq,hg',hw⟩,?_,?_⟩
  · change Label d (torus P ρ place)
    rw [← H.image]
    exact ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩
  intro i t φ
  refine ⟨(H.agree i t φ).1,?_⟩
  change iteratedDeriv i (fun r => Lap (fun _ : E 3 => (0:ℝ)) (place (revPoint P ρ t φ r))) 0 = 0
  simp [Lap,InnerProductSpace.laplacian_const]

lemma ray (x φ r : ℝ) :
    d.atR (foot P ρ place x φ) r = revPoint P ρ (inverse P ρ x) φ r := H.chart.ray x φ r

lemma surface (x φ : ℝ) : foot P ρ place x φ ∈ d.surface := H.chart.surface x φ

lemma gap (x φ : ℝ) : d.κ (foot P ρ place x φ) = 1/(radius P ρ x)^3 := H.chart.gap x φ

lemma source (s x φ : ℝ) (j : ℕ) :
    Limit j (fun h => read d.q d P ρ place x φ (h*s)/h -
      ShapeTaylor.trunc (j+1) (qterm P) (ρ,x) s h) 0 := H.chart.source s x φ j

lemma smooth_mean : Smooth d.closed (WeightedLap l d.p) := by
  intro x hx
  have hs := H.geom.mean_smooth x hx
  exact (Zoom.lap_inf hs).add ((contDiffAt_const.div (Rotation.tau_smooth 2).contDiffAt
    (H.half x hx).ne').mul ((hs.fderiv_right (by simp)).clm_apply contDiffAt_const))

lemma mean (s x φ : ℝ) (j : ℕ) :
    Limit j (fun h => read (WeightedLap l d.p) d P ρ place x φ (h*s) -
      ShapeTaylor.trunc (j+1) (pterm P) (ρ,x) s h) 0 := by
  have hs : ContDiffAt ℝ ∞ (read (WeightedLap l d.p) d P ρ place x φ) 0 :=
    H.chart.regular x φ H.smooth_mean
  apply (dilated hs s j).congr
  filter_upwards with h
  rw [← p_sum]
  unfold ShapePlace.read
  simp_rw [H.ray]
  exact congrArg (fun c : ℝ => WeightedLap l d.p (revPoint P ρ (inverse P ρ x) φ (h*s)) - c)
    (Finset.sum_congr rfl fun i _ => by
      rw [show iteratedDeriv i (fun r => WeightedLap l d.p (revPoint P ρ (inverse P ρ x) φ r)) 0 = _
        from (H.agree i (inverse P ρ x) φ).2])

end Site

end Corner.FibreSite
