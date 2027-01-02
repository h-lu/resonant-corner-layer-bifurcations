module
public import Resonant.WavePhase.Chord

@[expose] public noncomputable section
namespace Corner.WavePhase
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
variable {F : Phase A}
variable {b : Chord n} {u : E n × E n}

namespace Phase
variable (F : Phase A)

lemma difference (x y p : E n) :
    ⟪x-y,F.mixed ((x,y),p)⟫ = F.S (x,p) - F.S (y,p) := by
  let b : Chord n := ((x,y),p)
  have hc : Continuous (segment b) := by unfold segment; fun_prop
  have hd (s : ℝ) : HasDerivAt (segment b) (x-y,0) s := by
    have he := (((hasDerivAt_id' s).smul_const (x-y)).const_add y).prodMk (hasDerivAt_const s p)
    rw [one_smul] at he
    exact he
  have ht := (RayPath.spatial_reg F.smooth).continuous.comp hc
  let L := InnerProductSpace.toDual ℝ (E n) (x-y)
  have he (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (F.S ∘ segment b) (L (spatial F.S (segment b s))) s := by
    apply ((F.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hd s)).congr_deriv
    rw [← RayPath.spatial_eval,real_inner_comm]
    rfl
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt he
    ((L.continuous.comp ht).intervalIntegrable _ _)
  rw [L.intervalIntegral_comp_comm (f := fun t => spatial F.S (segment b t)) (ht.intervalIntegrable (0:ℝ) 1)] at hi
  rw [mixed_eq]
  simpa only [b,Function.comp_apply,segment,zero_smul,add_zero,one_smul,
    show y+(x-y)=x by abel,L,
    InnerProductSpace.toDual_apply_apply] using hi

def jacobian (b : Chord n) := fderiv ℝ (fun p => F.mixed (b.1,p)) b.2
def det (b : Chord n) := (F.jacobian b).toLinearMap.det

lemma jac_reg : ContDiff ℝ ∞ F.jacobian := by
  have ht : ContDiff ℝ ∞ (Function.uncurry (fun b : Chord n => fun p => F.mixed (b.1,p))) :=
    F.mixed_reg.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact ht.fderiv (g := Prod.snd) contDiff_snd (by simp)

lemma jac_outer (hp : 3 < ‖b.2‖) : F.jacobian b = ContinuousLinearMap.id ℝ (E n) := by
  have he : (fun p => F.mixed (b.1,p)) =ᶠ[𝓝 b.2] id := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with p ht
    exact F.outer _ _ (le_of_lt ht)
  rw [jacobian,he.fderiv_eq,fderiv_id]

lemma jac_center (p : E n) :
    F.jacobian ((0,0),p) = ContinuousLinearMap.id ℝ (E n) := by
  have he : (fun p => F.mixed ((0,0),p)) = id :=
    funext fun p => (F.diagonal _ p).trans (F.center p)
  unfold jacobian
  dsimp only
  rw [he,fderiv_id]

end Phase

end Corner.WavePhase
