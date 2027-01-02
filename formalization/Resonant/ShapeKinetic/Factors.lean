module
public import Resonant.ShapeSlide.Parity

@[expose] public noncomputable section
namespace Corner.ShapeKinetic
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapeAngle (base)

def width (P : Revolution) (p : Plane) (r : ℝ) := Band.bval (base P p.1) (r,p.2)
def stretch (P : Revolution) (p : Plane) (r : ℝ) := Band.cval (base P p.1) (r,p.2)
def radius (P : Revolution) (p : Plane) (_ : ℝ) := (base P p.1).a p.2
def twist (P : Revolution) (p : Plane) (_ : ℝ) := Band.slope (base P p.1) (0,p.2)
def volume (P : Revolution) (p : Plane) (r : ℝ) := Band.logw (base P p.1) (r,p.2)

lemma rescale (hf : TorusFamily P) (hu : Radial P.I U) :
    Radial P.I (fun p r => U p (r*radius P p r)) := by
  constructor
  · intro p hp
    have hs := hu.smooth p hp
    have ht : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => radius P q.1 q.2) (p,0) :=
      ((ShapeAngle.radius_smooth hf _ hp.1).2 p.2).comp (f := Prod.fst) (p,0) contDiffAt_fst
    rw [← zero_mul (radius P p 0)] at hs
    exact hs.comp (f := fun q : Plane × ℝ => (q.1,q.2*radius P q.1 q.2)) (p,0)
      (contDiffAt_fst.prodMk (contDiffAt_snd.mul ht))
  intro ρ hr x
  funext r
  simp only [radius,hu.periodic _ hr,(ShapeAngle.frame hf hr).per x]

lemma width_reg (hf : TorusFamily P) : Radial P.I (width P) :=
  rescale hf (ShapeMetric.radial_width hf)

lemma stretch_reg (hf : TorusFamily P) : Radial P.I (stretch P) :=
  rescale hf (ShapeMetric.radial_stretch hf)

lemma radius_reg (hf : TorusFamily P) : Radial P.I (radius P) :=
  ShapeMetric.extend (ShapeAngle.radius_smooth hf)

lemma twist_reg (hf : TorusFamily P) : Radial P.I (twist P) :=
  ShapeMetric.quotient (ShapeMetric.extend
    (ShapeAngle.derivative hf.1 (ShapeAngle.radius_smooth hf))) (radius_reg hf)
    fun _ hp => ((ShapeAngle.frame hf hp.1).pos _).ne'

lemma width_zero (P : Revolution) (p : Plane) : width P p 0 = radius P p 0 := by
  change (base P p.1).b (0*(base P p.1).a p.2) p.2 = _
  rw [zero_mul,Strip.Frame.zero_b]
  rfl

lemma stretch_zero (hf : TorusFamily P) (hp : p ∈ Sector P.I) :
    stretch P p 0 = 1 := by
  change (base P p.1).c (0*(base P p.1).a p.2) p.2 = _
  rw [zero_mul,(ShapeAngle.frame hf hp.1).zero_c]

lemma volume_reg (hf : TorusFamily P) : Radial P.I (volume P) := by
  constructor
  · intro p hp
    have ha : 0 < radius P p 0 := (ShapeAngle.frame hf hp.1).pos _
    have hb : 0 < width P p 0 := by rwa [width_zero]
    have hc : 0 < stretch P p 0 := by rw [stretch_zero hf hp]; exact one_pos
    have hr := ShapeAngle.pos hf hp.1
    have he : 0 < (radius P p 0)^2*stretch P p 0 / (p.1 * width P p 0 ^ 1) := by positivity
    exact (((((radius_reg hf).smooth p hp).pow 2).mul ((stretch_reg hf).smooth p hp)).div
      (contDiffAt_fst.fst.mul (((width_reg hf).smooth p hp).pow 1))
      (mul_pos hr (pow_pos hb _)).ne').sqrt he.ne' |>.log (Real.sqrt_pos.mpr he).ne'
  intro ρ hr x
  funext r
  exact (Band.log_smooth (ShapeAngle.frame hf hr)).per r x

end Corner.ShapeKinetic
