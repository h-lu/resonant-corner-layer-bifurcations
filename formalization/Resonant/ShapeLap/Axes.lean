module
public import Resonant.ShapePlace.Data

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

section
open OrthogonalTube

lemma radial (hf : ContDiffAt ℝ ∞ F p) (hg : DifferentiableAt ℝ G p) :
    D R (fun q => G q * D R F q) p =
      deriv (fun t => G (t,p.2) * deriv (fun y => F (y,p.2)) t) p.1 := by
  have ht : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he := OrthogonalTube.rad (F := fun q => G q * D R F q)
    (hg.mul ((D_smooth hf R).differentiableAt (by simp)))
  symm
  apply HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq he ?_)
  filter_upwards [ht.eventually (D_near hf)] with t hh
  exact congrArg (G (t,p.2) * ·) (OrthogonalTube.rad hh).deriv

lemma tangent (hf : ContDiffAt ℝ ∞ F p) (hg : DifferentiableAt ℝ G p) :
    D T (fun q => G q * D T F q) p =
      deriv (fun t => G (p.1,t,p.2.2) * deriv (fun y => F (p.1,y,p.2.2)) t) p.2.1 := by
  have ht : Tendsto (fun t => (p.1,t,p.2.2)) (𝓝 p.2.1) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have he := tan (F := fun q => G q * D T F q)
    (hg.mul ((D_smooth hf T).differentiableAt (by simp)))
  symm
  apply HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq he ?_)
  filter_upwards [ht.eventually (D_near hf)] with t hh
  exact congrArg (G (p.1,t,p.2.2) * ·) (tan hh).deriv

lemma angular (hf : ContDiffAt ℝ ∞ F p) :
    D OrthogonalTube.P (D OrthogonalTube.P F) p =
      iteratedDeriv 2 (fun y => F (p.1,p.2.1,y)) p.2.2 := by
  have ht : Tendsto (fun t => (p.1,p.2.1,t)) (𝓝 p.2.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have he := ang ((D_smooth hf OrthogonalTube.P).differentiableAt (by simp))
  rw [iteratedDeriv_succ',iteratedDeriv_one]
  symm
  apply HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq he ?_)
  filter_upwards [ht.eventually (D_near hf)] with t hh
  exact (ang hh).deriv

end

end Corner.ShapeLap
