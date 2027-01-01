module
public import Resonant.GroundForm.Reflection

@[expose] public noncomputable section
namespace Corner.GroundForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
variable {F G : Strip.Field} {d₁ d₂ : ℝ → ℂ} {U V : Line} {p₀ : Plane} {y₁ y₂ : Meridian.H}

def alongX (F : Strip.Field) (p : Plane) := deriv (fun t => F (p.1,t)) p.2

lemma alongX_eq (hF : Slab h F) (p : Plane) :
    alongX F p = fderiv ℝ F p (0,1) :=
  ((hF.smooth.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

lemma tangential (hF : Slab h F) : Slab h (alongX F) := by
  constructor
  · rw [show alongX F = fun p => fderiv ℝ F p (0,1) from funext (alongX_eq hF)]
    exact (hF.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · exact fun z => deriv_periodic (hF.per z)
  intro p hp
  have he : (fun t => F (p.1,t)) = fun _ => (0:ℝ) := funext fun t => hF.off _ hp
  rw [alongX,he,deriv_const]

lemma dx_field (hF : Slab h F) : dx (asWave F) = asWave (alongX F) := by
  funext z x
  have hd : DifferentiableAt ℝ (fun t => F (z,t)) x :=
    (hF.smooth.comp (f := fun t => (z,t)) (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) x
  exact hd.hasDerivAt.ofReal_comp.deriv

lemma dx_product (hF : Slab h F) (hu : Carrier.Radial U) (hd : Carrier.Circular d₁) :
    dx (asWave F * tensor U d₁) =
      asWave (alongX F) * tensor U d₁ + asWave F * tensor U (deriv d₁) := by
  rw [← dx_field hF,← Carrier.tensor_x U hd]
  funext z x
  exact ((has_dx hF.rapid z x).mul (has_dx (Carrier.tensor_ok hu hd) z x)).deriv

lemma interchange (F : Strip.Field) (U V : Line) (d e : ℝ → ℂ) :
    bracket (asWave F * tensor V d) (tensor U e) =
      bracket (tensor U d) (asWave F * tensor V e) := by
  apply congrArg cylInt
  funext z x
  simp only [Pi.mul_apply,asWave,tensor,axial,Meridian.angular,Complex.star_def,map_mul,
    Complex.conj_ofReal]
  ring

end Corner.GroundForm
