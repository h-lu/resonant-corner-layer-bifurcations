module
public import Resonant.Rotation.Trace

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

lemma linearize (hx : 0 < tau (quotient (k+1) j x)) (e : E (j+1)) (a : E (k+1)) :
    ray (dir (k := k) (j := j) x) a = ray e a +
      (tau a / tau (quotient (k+1) j x)) • (x - ray e (quotient (k+1) j x)) := by
  have he := congrArg (big k j).snd (recover hx)
  rw [ray_snd] at he
  apply (big k j).ext
  · rw [map_add,map_smul,map_sub,ray_fst,ray_fst,ray_fst,front,sub_self,smul_zero,add_zero]
  rw [map_add,map_smul,map_sub,ray_snd,ray_snd,ray_snd,← he,← smul_sub,smul_smul,
    div_mul_cancel₀ _ hx.ne',smul_sub,add_sub_cancel]

def slope (p : Field (k+1)) (a : E (k+1)) : ℝ := tau (gradient p a) / tau a

lemma slope_diff (hp : ContDiffAt ℝ 2 p a) (ha : 0 < tau a) :
    DifferentiableAt ℝ (slope p) a := by
  have ht : Differentiable ℝ (tau (N := k+1)) := (tau_smooth k).differentiable (by simp)
  have hg : DifferentiableAt ℝ (tau ∘ gradient p) a := (ht _).comp a (grad_diff hp)
  rw [show slope p = (tau ∘ gradient p) * tau⁻¹ from funext fun _ => div_eq_mul_inv ..]
  exact hg.mul ((ht a).inv ha.ne')

lemma jacobi (hx : 0 < tau (quotient (k+1) j x)) (hp : ContDiffAt ℝ 2 p (quotient (k+1) j x)) :
    let L := ray (k := k) (dir (k := k) (j := j) x)
    let Q := quotient (k+1) j
    let P := fderiv ℝ Q x
    fderiv ℝ (gradient (p ∘ Q)) x =
      L.comp ((fderiv ℝ (gradient p) (Q x)).comp P) +
        slope p (Q x) • (ContinuousLinearMap.id ℝ _ - L.comp P) := by
  intro L Q P
  have hd : HasFDerivAt Q P x := (diff hx).hasFDerivAt
  have hl := L.hasFDerivAt.comp x ((grad_diff hp).hasFDerivAt.comp x hd)
  have hr := (hasFDerivAt_id (𝕜 := ℝ) x).sub (L.hasFDerivAt.comp x hd)
  have hs := (slope_diff hp hx).hasFDerivAt.comp x hd
  have he := hl.add (hs.smul hr)
  have hz : ((id : E (k+1+j) → E (k+1+j)) - (L ∘ Q)) x = 0 := sub_eq_zero.mpr (recover hx).symm
  rw [hz,ContinuousLinearMap.smulRight_zero,add_zero] at he
  apply (he.congr_of_eventuallyEq _).fderiv
  have hc : Continuous (tau ∘ Q) := (tau_smooth k).continuous.comp (continuous k j)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx),
    (continuous k j).continuousAt.eventually (hp.eventually (by decide))] with y hy hy'
  exact (grad hy (hy'.differentiableAt (by decide))).trans (linearize hy _ _)

end Corner.Rotation
