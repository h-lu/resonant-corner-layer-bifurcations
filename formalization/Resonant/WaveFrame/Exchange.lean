module
public import Resonant.WaveFrame.Subtract

@[expose] public noncomputable section
namespace Corner.WaveFrame
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
open WavePhase (Phase Chord linear)
open Virial (divergence)
open Physical (standard)
variable {F : Phase A} {b : Chord n} {u : E n × E n} {k : ℕ} {θ : ℝ}
open WaveDecay (Region root error kernel envelope)
open Real (cos sin)
open scoped Real FourierTransform SchwartzMap
variable {f g : E n → ℝ} {K D : Set (E n)} {R : Region F r}

lemma exchange (hk : IsCompact K) (hf : Continuous f) (F : Phase A) (h : ℝ)
    (hg : ∀ x ∈ K, ∀ y ∈ K, F.Good (x,y)) :
    Integrable (density F K h f-flat K h f) ∧
    (∫ p, density F K h f p - flat K h f p) =
      ∫ u in K ×ˢ K, f u.1 * f u.2 * kernel F h u.1 u.2 := by
  let Z := K ×ˢ K
  let g (u : State n) (p : E n) := f u.1 * f u.2 * core F h u p
  have hc : Continuous (Function.uncurry g) :=
    ((hf.comp continuous_fst.fst).mul (hf.comp continuous_fst.snd)).mul (core_cont F h)
  have hm : IsCompact (window n) := isCompact_closedBall ..
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict Z).prod (volume.restrict (window n))) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact ((hk.prod hk).prod hm)
  have he (p : E n) : (density F K h f-flat K h f) p = ∫ u in Z, g u p := compare hk hf F h p
  have hz (p : E n) (hp : p ∉ window n) : (density F K h f-flat K h f) p = 0 := by
    rw [he]
    simp [g,outside F h _ hp]
  constructor
  · apply (integrableOn_iff_integrable_of_support_subset (s := window n)
      (fun p hp => Classical.byContradiction fun h => hp (hz p h))).mp
    rw [funext he]
    exact hi.integral_prod_right
  change (∫ p, (density F K h f-flat K h f) p) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,funext he,
    ← integral_integral_swap (f := g) hi]
  refine setIntegral_congr_fun (hk.prod hk).measurableSet fun u hu => ?_
  dsimp only [g]
  rw [integral_const_mul,integrate_core (u := u) (hg u.1 hu.1 u.2 hu.2)]

end Corner.WaveFrame
