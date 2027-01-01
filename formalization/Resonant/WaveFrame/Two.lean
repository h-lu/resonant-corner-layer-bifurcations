module
public import Resonant.WaveFrame.Plancherel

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

def correlation (f g : E n → ℝ) (u : State n) :=
  f u.1 * f u.2 * cos (g u.1 - g u.2)

lemma square (hk : IsCompact K) (hf : Continuous f) :
    (∫ x in K, f x)^2 = ∫ u in K ×ˢ K, f u.1 * f u.2 := by
  have hi : IntegrableOn (fun u : State n => f u.1 * f u.2) (K ×ˢ K) :=
    ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).continuousOn.integrableOn_compact
      (hk.prod hk)
  erw [setIntegral_prod _ hi]
  simp_rw [integral_const_mul,integral_mul_const]
  rw [sq]

lemma correlate (hk : IsCompact K) (hf : Continuous f) (hg : Continuous g) :
    power K f g = ∫ u in K ×ˢ K, correlation f g u := by
  have hi {f : E n → ℝ} (he : Continuous f) :
      IntegrableOn (fun u : State n => f u.1 * f u.2) (K ×ˢ K) :=
    ((he.comp continuous_fst).mul (he.comp continuous_snd)).continuousOn.integrableOn_compact
      (hk.prod hk)
  have hc : Continuous (fun x => f x * cos (g x)) := hf.mul (Real.continuous_cos.comp hg)
  have hs : Continuous (fun x => f x * sin (g x)) := hf.mul (Real.continuous_sin.comp hg)
  rw [power,square hk hc,square hk hs,← integral_add (hi hc) (hi hs)]
  refine setIntegral_congr_fun (hk.prod hk).measurableSet fun u _ => ?_
  dsimp only [correlation]
  rw [Real.cos_sub]
  ring

lemma root_cont (F : Phase A) : Continuous (WaveDecay.root F) :=
  (F.det_reg.continuous.comp ((continuous_fst.prodMk continuous_fst).prodMk
    continuous_snd)).sqrt

def core (F : Phase A) (h : ℝ) (u : State n) (p : E n) :=
  WaveDecay.root F (u.1,p) * WaveDecay.root F (u.2,p) *
    cos (⟪u.1-u.2,F.mixed (u,p)⟫ / h) - cos (⟪u.1-u.2,p⟫ / h)

lemma core_cont (F : Phase A) (h : ℝ) : Continuous (Function.uncurry (core F h)) := by
  have ht := root_cont F
  have hm := F.mixed_reg.continuous
  unfold Function.uncurry core
  fun_prop

lemma compare (hk : IsCompact K) (hf : Continuous f) (F : Phase A) (h : ℝ) (p : E n) :
    density F K h f p - flat K h f p =
      ∫ u in K ×ˢ K, f u.1 * f u.2 * core F h u p := by
  have hi {f g : E n → ℝ} (he : Continuous f) (hg : Continuous g) :
      IntegrableOn (correlation f g) (K ×ˢ K) := by
    apply ContinuousOn.integrableOn_compact (hk.prod hk)
    unfold correlation
    fun_prop
  have hr : Continuous (fun x => f x * WaveDecay.root F (x,p)) :=
    hf.mul ((root_cont F).comp (continuous_id.prodMk continuous_const))
  have hs : Continuous (fun x => F.S (x,p)/h) :=
    (F.smooth.continuous.comp (continuous_id.prodMk continuous_const)).div_const h
  have hl : Continuous (fun x => ⟪x,p⟫/h) := by fun_prop
  rw [density,flat,correlate hk hr hs,correlate hk hf hl,← integral_sub (hi hr hs) (hi hf hl)]
  refine setIntegral_congr_fun (hk.prod hk).measurableSet fun u _ => ?_
  dsimp only [correlation,core]
  rw [F.difference,inner_sub_left,sub_div,sub_div]
  ring

end Corner.WaveFrame
