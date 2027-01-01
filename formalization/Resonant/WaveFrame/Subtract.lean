module
public import Resonant.WaveFrame.Two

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

def window (n : ℕ) := closedBall (0:E n) 4

lemma outside (F : Phase A) (h : ℝ) (u : State n) {p : E n} (hp : p ∉ window n) :
    core F h u p = 0 := by
  have hq : 3 < ‖p‖ := by
    simp only [window,mem_closedBall,dist_zero_right,not_le] at hp
    linarith
  unfold core WaveDecay.root
  rw [F.outer _ _ hq.le,F.det_outer (b := ((u.1,u.1),p)) hq,
    F.det_outer (b := ((u.2,u.2),p)) hq]
  simp

lemma integrate_core (hg : F.Good u) (h : ℝ) :
    (∫ p in window n, core F h u p) = kernel F h u.1 u.2 := by
  let a (p : E n) := WaveDecay.root F (u.1,p) * WaveDecay.root F (u.2,p)
  let b (p : E n) := cos (⟪u.1-u.2,F.mixed (u,p)⟫ / h)
  let L (p : E n) := cos (⟪u.1-u.2,p⟫ / h)
  have hr := root_cont F
  have hm := F.mixed_reg.continuous
  have hd := F.det_reg.continuous
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hl : Continuous L := by unfold L; fun_prop
  have hw : IsCompact (window n) := isCompact_closedBall ..
  have hi : IntegrableOn (fun p => a p * b p) (window n) :=
    (ha.mul hb).continuousOn.integrableOn_compact hw
  have hj : IntegrableOn (fun p => F.det (u,p)*b p) (window n) :=
    ((hd.comp (continuous_const.prodMk continuous_id)).mul hb).continuousOn.integrableOn_compact hw
  have he (p : E n) (hp : p ∉ window n) : error F (u,p)*b p = 0 := by
    have ho : 3 < ‖p‖ := by
      simp only [window,mem_closedBall,dist_zero_right,not_le] at hp
      linarith
    exact mul_eq_zero_of_left (WaveDecay.away F (u,0) ho 0) _
  have hc := hg.change hw.measurableSet L
  rw [show (fun p => F.mixed (u,p)) '' window n = window n from hg.image] at hc
  change (∫ p in window n, a p * b p - L p) = ∫ p, error F (u,p) * b p
  rw [integral_sub hi (hl.continuousOn.integrableOn_compact hw),hc,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  change _ - (∫ p in window n, F.det (u,p)*b p) = _
  rw [← integral_sub hi hj]
  exact setIntegral_congr_fun hw.measurableSet fun p _ => (sub_mul (a p) (F.det (u,p)) (b p)).symm

end Corner.WaveFrame
