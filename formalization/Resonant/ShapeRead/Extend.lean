module
public import Resonant.ShapeRead.Right

@[expose] public noncomputable section
namespace Corner.ShapeRead
open Set Filter Topology Metric MeasureTheory Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeBox (Hub)
open ShapeOrbit (observe)
open Orbit (translate grad action coefficientX coefficientZ localTest)
variable {i j k l m n : ℕ} {x z t : ℝ} {p q : Plane} {f : Wave} {y : Hub} {u : H}
  {W : Plane → Wave} {G : Hub → H} {ι : Type} {R : Regime ι} {b : Bool}

def across (r : Hub × Plane) : Hub := (r.1.1,(r.2,0)+r.1.2)

def stretch (G : Hub → H) (r : Hub × Plane) : H :=
  phase (r.1.2.2*r.2.1) • G (across r)

def quad (G : Hub → H) (r : Hub × Plane) : Quad :=
  ((stretch G r,right (stretch G) (0,1) r),right (stretch G) (1,0) r,
    right (right (stretch G) (1,0)) (0,1) r)

def enhance (G : Hub → H) (y : Hub) := quad G (y,0)

lemma across_zero (y : Hub) : across (y,0) = y := by
  change (y.1,(0:Orbit.Param)+y.2) = _
  simp

lemma across_smooth : ContDiff ℝ ∞ across := by
  unfold across
  fun_prop

lemma factor_smooth : ContDiff ℝ ∞ (fun r : Hub × Plane => phase (r.1.2.2*r.2.1)) :=
  Orbit.phase_smooth.comp (by fun_prop)

lemma stretch_eq (W : Plane → Wave) (y : Hub) (p : Plane) :
    stretch (observe W) (y,p) = Orbit.translate p (observe W y) := by
  rw [Orbit.translate_eq,observe,Orbit.compose]
  rfl

lemma translated {F : Hub × Plane → H} (hu : Orbit.Smooth u)
    (he : ∀ p, F (y,p) = Orbit.translate p u) (v p : Plane) :
    right F v (y,p) = Orbit.translate p (grad v u) := by
  rw [Orbit.translate_eq,Orbit.moved_grad hu]
  change fderiv ℝ (fun q => F (y,q)) p v = _
  rw [funext he]
  let L := ContinuousLinearMap.inl ℝ Plane ℝ
  have hh := (hu.global.differentiable (by simp) (L p)).hasFDerivAt.comp p L.hasFDerivAt
  exact DFunLike.congr_fun hh.fderiv v

lemma enhance_eq (hr : rapidWave (W y.1)) :
    enhance (observe W) y = full (observe W y) := by
  have hs : Orbit.Smooth (observe W y) := by
    rw [observe,Orbit.act hr]
    exact (Orbit.smooth_action (Orbit.move_rapid hr _)).contDiffAt
  have he := translated hs (stretch_eq W y)
  have hz := translated (hs.grad (1,0)) (he (1,0))
  rw [enhance,quad,hz,he,he,stretch_eq]
  simp only [Orbit.translate_zero,full]

theorem point (hr : rapidWave (W y.1)) (p : Plane) :
    readAt p (enhance (observe W) y) =
      phase (p.1 * y.2.2) * W y.1 (p.1+y.2.1.1) (p.2+y.2.1.2) := by
  rw [enhance_eq hr,observe,Orbit.act hr,recover (Orbit.move_rapid hr _),
    Orbit.move_apply,mul_comm p.1]

end Corner.ShapeRead
