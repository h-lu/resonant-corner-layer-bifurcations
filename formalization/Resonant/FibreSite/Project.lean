module
public import Resonant.FibreSite.Data

@[expose] public noncomputable section
namespace Corner.FibreSite
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit ShapePlace
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {V : Family 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ} {A : Coeff (3+l)} {U : Family (3+l)}
    {L : FibreJet.Drift P}
open JetPull (Slot)
variable {X : Slot → E 3} {F G : Slot → ℝ} {p : Slot} {f : Field 3}

abbrev chartMap (P : Revolution) (ρ : ℝ) (d : Data 3) := tube d (foot P ρ place)
open OrthogonalTube

lemma column (hX : ContDiffAt ℝ ∞ X p) (e : Slot) :
    ⟪D e X p, EuclideanSpace.single (2 : Fin 3) (1:ℝ)⟫ = D e (Rotation.heightL 2 ∘ X) p := by
  rw [D_first hX (Rotation.heightL 2).contDiff.contDiffAt,ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.inner_single_right,Rotation.heightL,Fin.last]

lemma project (hm : OrthogonalTube.Metric true F G X p)
    (hf : ContDiffAt ℝ ∞ f (X p)) :
    let b := Rotation.heightL 2 ∘ X
    let a := f ∘ X
    fderiv ℝ f (X p) (EuclideanSpace.single 2 1) =
      D R b p * D R a p + D T b p / F p ^ 2 * D T a p +
        D OrthogonalTube.P b p / G p ^ 2 * D OrthogonalTube.P a p := by
  have he := congrArg (fderiv ℝ f (X p))
    (hm.atPoint.resolve (EuclideanSpace.single 2 1))
  simp only [map_add,map_smul,smul_eq_mul,column hm.smooth] at he
  dsimp only
  simp only [D_first hm.smooth hf]
  exact he.symm

open FibreShape (height)
open NormalODE (rd)

lemma Site.height (H : Site P ρ l d) (p : Slot) :
    Rotation.heightL 2 (chartMap P ρ d p) = FibreShape.height P (ρ,p.2.1) p.1 := by
  change Rotation.heightL 2 (d.atR (foot P ρ place p.2.1 p.2.2) p.1) = _
  rw [H.ray]
  rfl

lemma vertical (H : Site P ρ l d)
    (hm : OrthogonalTube.Metric true (OrthogonalTube.rate (base P ρ))
      (OrthogonalTube.radius (base P ρ)) (chartMap P ρ d) (r,x,φ))
    (hf : ContDiffAt ℝ ∞ f (chartMap P ρ d (r,x,φ))) :
    fderiv ℝ f (chartMap P ρ d (r,x,φ)) (EuclideanSpace.single 2 1) =
      rd (height P) 1 (ρ,x) r * deriv (fun t => f (chartMap P ρ d (t,x,φ))) r +
      ShapeMetric.diff (height P) (ρ,x) r * ShapeMetric.second P (ρ,x) r *
        deriv (fun t => f (chartMap P ρ d (r,t,φ))) x := by
  have ha := ((Rotation.heightL 2).contDiff.contDiffAt.comp _ hm.smooth).differentiableAt (by simp)
  have hb := (hf.comp _ hm.smooth).differentiableAt (by simp)
  have he := project hm hf
  dsimp only at he
  rw [← (OrthogonalTube.rad ha).deriv,← (tan ha).deriv,← (ang ha).deriv,
    ← (OrthogonalTube.rad hb).deriv,← (tan hb).deriv] at he
  have h₁ : ShapeMetric.second P (ρ,x) r =
      (OrthogonalTube.rate (base P ρ) (r,x,φ) ^ 2)⁻¹ := by
    have hg := hm.atPoint.gp
    have hw := hm.atPoint.bp
    change (OrthogonalTube.radius (base P ρ) (r,x,φ) / OrthogonalTube.rate (base P ρ) (r,x,φ)) /
      (OrthogonalTube.rate (base P ρ) (r,x,φ) * OrthogonalTube.radius (base P ρ) (r,x,φ)) = _
    field_simp
  rw [h₁,he]
  simp only [Function.comp_apply,H.height,rd,iteratedDeriv_one,ShapeMetric.diff,
    deriv_const',zero_div,zero_mul,add_zero,div_eq_mul_inv]

end Corner.FibreSite
