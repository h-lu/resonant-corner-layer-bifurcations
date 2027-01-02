module
public import Resonant.ShapeRead.Order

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

structure Valid (W : Plane → Wave) : Prop where
  smooth : ContDiffAt ℝ ∞ (observe W) 0
  rapid : ∀ᶠ y : Hub in 𝓝 0, rapidWave (W y.1)

def sample (W : Plane → Wave) (p : Plane) (r : Inputs) :=
  W (r.2.1,r.1) (p.1+r.2.2.1) (p.2+r.2.2.2)

def wave (W : Plane → Wave) (k l : ℕ) : Wave := fun z x =>
  iteratedDeriv k (fun t => iteratedDeriv l (fun u => W (t,u) z x) 0) 0

lemma Valid.germ (h : Valid W) (p : Plane) :
    readAt p ∘ start (observe W) =ᶠ[𝓝 0]
      (fun r : All => phase (p.1*r.1) * sample W p r.2) := by
  filter_upwards [(order_smooth.continuous.tendsto 0).eventually h.rapid] with r hr
  exact point (y := order r) hr p

lemma Valid.sample_at (h : Valid W) (p : Plane) :
    ContDiffAt ℝ ∞ (sample W p) 0 := by
  have hc : ContDiff ℝ ∞ (fun r : Inputs => ((0:ℝ),r)) := contDiff_const.prodMk contDiff_id
  have ht := ((readAt p).contDiff.contDiffAt.comp _ (start_at h.smooth)).comp
    (f := fun r : Inputs => ((0:ℝ),r)) 0 hc.contDiffAt
  apply ht.congr_of_eventuallyEq
  filter_upwards [(hc.continuous.tendsto 0).eventually (h.germ p)] with r hr
  simp only [mul_zero,Orbit.phase_zero,one_mul] at hr
  exact hr.symm

lemma phase_weight (z : ℝ) (c : ℂ) (j : ℕ) :
    iteratedDeriv j (fun t => phase (z*t)*c) 0 = (Complex.I*z)^j*c := by
  have ht : ContDiff ℝ ∞ (fun t => phase (z*t)) :=
    Orbit.phase_smooth.comp (contDiff_const.mul contDiff_id)
  have he : (fun t => phase (z*t)*c) = c • (fun t => phase (z*t)) :=
    funext fun _ => mul_comm .. 
  rw [he,iteratedDeriv_const_smul (ht.contDiffAt.of_le (by simp)),Orbit.phase_it]
  simp only [mul_zero,Orbit.phase_zero,mul_one,smul_eq_mul]
  exact mul_comm _ _

def scale (c : ℂ) : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ

lemma Valid.modulated (h : Valid W) (p : Plane) (j : ℕ) :
    readAt p ∘ sectionD j (start (observe W)) =ᶠ[𝓝 0]
      scale ((Complex.I*p.1)^j) ∘ sample W p := by
  refine (section_map (start_at h.smooth) j (readAt p) (h.germ p)).trans ?_
  exact Eventually.of_forall fun r => phase_weight p.1 (sample W p r) j

theorem Valid.formula (h : Valid W) (p : Plane) (j k l : ℕ) :
    readAt p ∘ form (observe W) j k l =ᶠ[𝓝 0]
      fun q => (Complex.I*p.1)^j • Function.uncurry (wave W k l) (p+q) :=
  twice (section_at (start_at h.smooth) j) (h.sample_at p) (readAt p)
    (scale ((Complex.I*p.1)^j)) (h.modulated p j) k l

end Corner.ShapeRead
