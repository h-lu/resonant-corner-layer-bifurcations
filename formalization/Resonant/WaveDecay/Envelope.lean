module
public import Resonant.WaveDecay.Decay

@[expose] public noncomputable section
namespace Corner.WaveDecay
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
variable {a : Param n} {f g : E n → ℝ} {X : E n → E n}
variable {H : Region F r}

def scale (h : ℝ) (z : E n × E n) := envelope n (‖z.1-z.2‖/h)
def mass (n : ℕ) := ∫ v : E n, envelope n ‖v‖

lemma mass_nonneg (n : ℕ) : 0 ≤ mass n :=
  integral_nonneg fun _ => by unfold envelope; positivity

lemma scale_cont (hh : 0 < h) : Continuous (scale (n := n) h) := by
  unfold scale envelope
  fun_prop (disch := intros; positivity)

lemma side (hh : 0 < h) (x : E n) (K : Set (E n)) :
    (∫ y in K, scale h (x,y)) ≤ h^n * mass n := by
  let f (y : E n) := envelope n ‖h⁻¹ • y‖
  have hi : Integrable f := (integrable_envelope n).comp_smul (inv_ne_zero hh.ne')
  have he : (fun y => scale h (x,y)) = fun y => f (x-y) := by
    ext y
    simp [scale,f,norm_smul,Real.norm_eq_abs,abs_of_pos hh,div_eq_inv_mul]
  rw [he]
  have ht : Integrable (fun y => f (x-y)) :=
    (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hi
  refine (setIntegral_le_integral ht (Eventually.of_forall fun _ => ?_)).trans_eq ?_
  · dsimp [f,envelope]; positivity
  · rw [integral_sub_left_eq_self]
    simpa only [E,finrank_euclideanSpace,Module.finrank_self,Fintype.card_fin,
      smul_eq_mul,mass] using Measure.integral_comp_inv_smul_of_nonneg volume
        (fun v : E n => envelope n ‖v‖) hh.le


end Corner.WaveDecay
