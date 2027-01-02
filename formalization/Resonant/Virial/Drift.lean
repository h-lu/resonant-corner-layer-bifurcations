module
public import Resonant.Virial.Test
public import Resonant.Crossing.Strict
public import Resonant.Reference.LogOne
public import Corner.Comparison

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Counting Physical
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {W : Coeff N} {v : Normal} {X : E N → E N}

open Crossing

def Regular (d : Data N) (U : Family N) (h : ℝ) :=
  ∀ x ∈ d.closed, ContDiffAt ℝ 1 (Function.uncurry (Z d U)) (h,x)

lemma regular (hd : Geometry d) (hs : SmoothN d U) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Regular d U h := by
  filter_upwards [hs,self_mem_nhdsWithin] with h hs hh x hx
  have hp := (hd.mean_smooth _ hx).comp (f := Prod.snd) (h,x) contDiffAt_snd
  exact ((contDiffAt_const.mul ((hs.2 _ hx).sub hp)).div contDiffAt_fst
    (show 0 < h from hh).ne').of_le (by simp)

lemma Regular.space (hs : Regular d U h) (hx : x ∈ d.closed) : ContDiffAt ℝ 1 (Z d U h) x :=
  (hs _ hx).comp x (f := fun y => (h,y)) (contDiffAt_const.prodMk contDiffAt_id)

def drift (d : Data N) (U : Family N) (h : ℝ) (x : E N) :=
  logD 1 (fun t => Z d U t x) h

lemma drift_eq (hs : Regular d U h) (hx : x ∈ d.closed) :
    drift d U h x = h * changeH (Z d U) h x := by
  have he := changeH_deriv ((hs _ hx).differentiableAt one_ne_zero)
  rw [drift,RefBuild.log_one he.differentiableAt,he.deriv]

lemma Regular.drift_cont (hs : Regular d U h) : ContinuousOn (drift d U h) d.closed := by
  have he : ContinuousOn (changeH (Z d U) h) d.closed :=
    fun x hx => ((changeH_cts (hs _ hx)).comp (f := fun y => (h,y))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact (continuousOn_const.mul he).congr fun _ hx => drift_eq hs hx

lemma speed_point (hh : 0 < h) (hs : Regular d U h) (hm : Mode d h (U h) a φ) (hx : x ∈ d.Ω) :
    φ x * logD 1 (fun t => P d t (U t) φ x) h =
      2*h^2 * ‖gradient φ x‖^2 + drift d U h x * φ x^2 - 2 * weak d U h a φ φ x := by
  have ht := changeH_deriv ((hs x (subset_closure hx)).differentiableAt one_ne_zero)
  have hg := (((hasDerivAt_id' h).pow 2).mul_const (-(Lap φ x))).add (ht.mul_const (φ x))
  have hg' := hg.congr_of_eventuallyEq
    (show (fun t => P d t (U t) φ x) =ᶠ[𝓝 h] _ from by
      filter_upwards [lt_mem_nhds hh] with t hp
      simp only [P,Lin,Z,Pi.add_apply,Pi.pow_apply]
      field_simp)
  rw [RefBuild.log_one hg'.differentiableAt,hg'.deriv,drift_eq hs (subset_closure hx),
    weak,real_inner_self_eq_norm_sq]
  have he : -(h^2) * Lap φ x + Z d U h x * φ x = a*φ x := by
    refine Eq.trans ?_ (hm.2.2 x hx)
    rw [P,Lin,Z]
    field_simp
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  linear_combination 2 * φ x * he

def speedDensity (d : Data N) (U : Family N) (h : ℝ) (φ : Field N) (x : E N) :=
  2*h^2 * ‖gradient φ x‖^2 + drift d U h x * φ x^2

lemma speed_value (s : Lower d U c C h) (hs : Regular d U h) (hm : Mode d h (U h) a φ) :
    IntegrableOn (speedDensity d U h φ) d.Ω ∧
      speedForm d U h φ = (∫ x in d.Ω, speedDensity d U h φ x) := by
  have hi : IntegrableOn (speedDensity d U h φ) d.Ω :=
    int s.geom ((continuousOn_const.mul ((grad hm.1).norm.pow 2)).add
      (hs.drift_cont.mul ((cont hm.1).pow 2)))
  have he : speedForm d U h φ = ∫ x in d.Ω, speedDensity d U h φ x -
      2*weak d U h a φ φ x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem s.geom.isOpen.measurableSet] with x hx
    exact speed_point s.pos hs hm hx
  obtain ⟨hj,hj'⟩ := energy_test s hm
  rw [integral_sub hi (hj.const_mul 2),integral_const_mul,hj',mul_zero,sub_zero] at he
  exact ⟨hi,he⟩

end Corner.Virial
