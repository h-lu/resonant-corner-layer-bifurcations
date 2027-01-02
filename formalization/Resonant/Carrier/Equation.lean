module
public import Resonant.Carrier.Product

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


def angularError (v : Normal) (M : Cylinder) (h t : ℝ) (a : ℝ → ℂ) (x : ℝ) : ℂ :=
  (-(t*v.a : ℝ):ℂ) * a x + (-((h*M.ρ)^2:ℝ):ℂ) * deriv (deriv a) x

lemma Circular.scale (ha : Circular a₀) (s : ℂ) : Circular (fun x => s*a₀ x) :=
  ⟨contDiff_const.mul ha.smooth,fun x => congrArg (s*·) (ha.per x)⟩

lemma error_ok (v : Normal) (M : Cylinder) (h t : ℝ) (ha : Circular a₀) :
    Circular (angularError v M h t a₀) := (ha.scale _).add (ha.first.first.scale _)

lemma equation (hu : Radial U) (ha : Circular a₀)
    (he : ShiftedSolve v.lower (forcingLine v) U (t*v.a)) (M : Cylinder) (h : ℝ) :
    Strong v M h (tensor (forcingLine v) a₀ + tensor U (angularError v M h t a₀))
      (tensor U a₀) := by
  intro z x
  rw [tensor_z (hu.reg.differentiable (by simp)),tensor_z (hu.first.reg.differentiable (by simp)),
    tensor_x U ha,tensor_x U ha.first]
  have hy := he.2.2 z
  simp only [Corner.A,iteratedDeriv_succ,iteratedDeriv_zero] at hy
  have hc := congrArg Complex.ofReal hy
  simp only [Pi.add_apply,tensor,Pi.mul_apply,axial,angular,angularError]
  push_cast at hc ⊢
  linear_combination a₀ x * hc

structure Response (v : Normal) (t p : ℝ) (U : Line) : Prop where
  radial : Radial U
  solves : ShiftedSolve v.lower (forcingLine v) U (t*v.a)
  value : p = ∫ z, forcingLine v z * U z

lemma response (hv : Calibrated v) (ht : 0 ≤ t) (hne : t ≠ 1)
    (hp : ResolventMoment v t p) : ∃ U, Response v t p U := by
  obtain ⟨U,hU,_,hp⟩ := hp
  exact ⟨U,regular hv ht hne hU,hU,hp⟩

def average (a : ℝ → ℂ) := (∫ x in (0:ℝ)..period, a x) / (period:ℂ)
def pair (a b : ℝ → ℂ) := average (fun x => star (a x)*b x)

lemma separated (F G : Line) (a b : ℝ → ℂ) :
    bracket (tensor F a) (tensor G b) = ((∫ z, F z * G z : ℝ):ℂ) * pair a b := by
  have he (z x : ℝ) : star (tensor F a z x)*tensor G b z x =
      ((F z * G z:ℝ):ℂ) * (star (a x)*b x) := by
    simp only [tensor,Pi.mul_apply,axial,angular,star_mul,Complex.star_def,Complex.conj_ofReal,
      Complex.ofReal_mul]
    ring
  unfold bracket cylInt pair average
  simp only [he,integral_mul_const,integral_complex_ofReal,
    intervalIntegral.integral_const_mul,mul_div_assoc]


end Corner.Carrier
