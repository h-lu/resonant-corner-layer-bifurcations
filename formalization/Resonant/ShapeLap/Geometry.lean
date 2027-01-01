module
public import Resonant.ShapeLap.Expand

@[expose] public noncomputable section
namespace Corner.ShapeLap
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
variable {X : Slot → E 3} {F G : Slot → ℝ} {p : Slot} {f : Field 3}

open OrthogonalTube

def factors (P : Revolution) (ρ x s : ℝ) : ShapeLimit.Coefficients where
  H := fun h => ShapeMetric.curvature P (ρ,x) (h*s)
  X := fun h => ShapeMetric.linear P (ρ,x) (h*s)
  Y := fun h => ShapeMetric.second P (ρ,x) (h*s)
  Z := fun h => ((base P ρ).b (h*s) x ^ 2)⁻¹

lemma germ (hf : TorusFamily P) (hr : ρ ∈ P.I) (x s : ℝ)
    {F : ShapeODE.Profile} (hc : ShapeTaylor.Radial P.I F) :
    ContDiffAt ℝ ∞ (fun h => F (ρ,x) (h*s)) 0 :=
  (hc.path hf.1).reg (ρ,x) ⟨hr,trivial⟩ s

lemma valid (hf : TorusFamily P) (hr : ρ ∈ P.I) (x s : ℝ) :
    Valid (factors P ρ x s) := by
  have hp : 0 < ShapeMetric.width P (ρ,x) 0 :=
    (ShapeMetric.nonzero hf ⟨hr,trivial⟩).1
  refine ⟨ShapeLimit.continuous (germ hf hr x s (ShapeMetric.radial_curvature hf)),
    ShapeLimit.continuous (germ hf hr x s (ShapeMetric.radial_linear hf)),
    ShapeLimit.continuous (germ hf hr x s (ShapeMetric.radial_second hf)),?_⟩
  exact ShapeLimit.continuous (((germ hf hr x s (ShapeMetric.radial_width hf)).pow 2).inv
    (by simpa using hp.ne'))

variable (H : Realization P ρ d g)
include H

lemma metricAt (hb : 0 < (base P ρ).b p.1 p.2.1) (hc : 0 < (base P ρ).c p.1 p.2.1) :
    OrthogonalTube.Metric true (OrthogonalTube.rate (base P ρ))
      (OrthogonalTube.radius (base P ρ)) (tube d (foot P ρ g)) p := by
  apply OrthogonalTube.metric H.rev.toFrame hc H.tube_smooth.contDiffAt
  have ht : ContinuousAt CylinderOp.pairOf p := continuousAt_fst.prodMk continuousAt_snd.fst
  have hu := H.rev.bs.continuous.continuousAt.comp (f := CylinderOp.pairOf) ht
  have hv := (H.rev.cs (p := CylinderOp.pairOf p) hc).continuousAt.comp ht
  rw [H.tube_eq]
  exact ((hu.eventually (lt_mem_nhds hb)).and (hv.eventually (lt_mem_nhds hc))).mono
    fun q h => sweep_regular H.rev g h.1 h.2

lemma near (x φ s : ℝ) :
    ∀ᶠ h in small, OrthogonalTube.Metric true (OrthogonalTube.rate (base P ρ))
      (OrthogonalTube.radius (base P ρ)) (tube d (foot P ρ g)) (h*s,x,φ) := by
  have hu := germ H.family H.inside x s (ShapeMetric.radial_width H.family)
  have hv := germ H.family H.inside x s (ShapeMetric.radial_stretch H.family)
  have h₀ := ShapeMetric.nonzero H.family (p := (ρ,x)) ⟨H.inside,trivial⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hu.continuousAt.eventually (lt_mem_nhds (by simpa only [zero_mul] using h₀.1)),
    hv.continuousAt.eventually (lt_mem_nhds (by simpa only [zero_mul] using h₀.2.1))] with h hb hc
  exact metricAt H hb hc

end Corner.ShapeLap
