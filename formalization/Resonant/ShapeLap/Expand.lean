module
public import Resonant.ShapeLap.Axes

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

lemma deriv_regular {u : Line} (hu : ContDiffAt ℝ ∞ u r) :
    DifferentiableAt ℝ (deriv u) r :=
  (hu.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)

lemma radial_part {u V B : Line} (hu : ContDiffAt ℝ ∞ u r)
    (hv : DifferentiableAt ℝ V r) (he : V = fun y => a * B y) (hp : 0 < V r) :
    deriv (fun y => V y * deriv u y) r / V r =
      iteratedDeriv 2 u r + (deriv B r / B r) * deriv u r := by
  change deriv (V * deriv u) r / V r = _
  rw [deriv_mul hv (deriv_regular hu),iteratedDeriv_succ',iteratedDeriv_one]
  have hn := hp.ne'
  rw [he] at hn ⊢
  rw [deriv_const_mul_field]
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  field_simp
  ring

lemma meridian_part (hm : M.toroidal = true) (u : Line) :
    deriv (fun t => co M.toroidal (rate M) (OrthogonalTube.radius M) (r,t,φ) *
      deriv u t) x / vol M.toroidal (rate M) (OrthogonalTube.radius M) (r,x,φ) =
    parallelLap M r u x := by
  simp only [co,vol,hm,ite_true,OrthogonalTube.rate,OrthogonalTube.radius,CylinderOp.speed,parallelLap]
  congr 2
  funext y
  by_cases hz : M.a y * M.c r y / M.ρ = 0
  · simp [hz]
  generalize M.a y * M.c r y / M.ρ = c at hz ⊢
  field_simp

theorem expand (hm : M.toroidal = true)
    (m : OrthogonalTube.Metric M.toroidal (rate M) (OrthogonalTube.radius M) X (r,x,φ))
    (hf : ContDiffAt ℝ ∞ f (X (r,x,φ))) :
    Lap f (X (r,x,φ)) =
      iteratedDeriv 2 (fun y => f (X (y,x,φ))) r +
      meanCurvature M x r * deriv (fun y => f (X (y,x,φ))) r +
      parallelLap M r (fun y => f (X (r,y,φ))) x +
      iteratedDeriv 2 (fun y => f (X (r,x,y))) φ / (M.b r x)^2 := by
  have hu := hf.comp _ m.smooth
  rw [← m.lap hf,radial hu m.dv,tangent hu m.dc,angular hu,add_div]
  have hs : ContDiffAt ℝ ∞ (fun y => f (X (y,x,φ))) r :=
    hu.comp (f := fun y => (y,x,φ)) r (contDiffAt_id.prodMk contDiffAt_const)
  have hv := m.dv.comp (f := fun y => (y,x,φ)) r
    (differentiableAt_id.prodMk (differentiableAt_const _))
  have he : vol M.toroidal (rate M) (OrthogonalTube.radius M) ∘ (fun y => (y,x,φ)) =
      fun y => (M.a x / M.ρ) * radialVolume M x y := by
    ext y
    simp [vol,hm,OrthogonalTube.rate,OrthogonalTube.radius,CylinderOp.speed,radialVolume]
    ring
  exact congrArg (· + iteratedDeriv 2 (fun y => f (X (r,x,y))) φ / (M.b r x)^2)
    (congrArg₂ (· + ·) (radial_part hs hv he m.vol_pos)
      (meridian_part (r := r) (x := x) (φ := φ) hm (fun y => f (X (r,y,φ)))))

end Corner.ShapeLap
