module
public import Resonant.Rotation.Operator
public import Resonant.Smooth.Product

@[expose] public noncomputable section
namespace Corner.FibreGauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} 
  {r s t h R : ℝ} {v : Normal}
open Physical (standard)
open Rotation (weighted heightL heightL_apply tau_smooth)
open Flatten (D)

def power (s : ℝ) (a : E (k+1)) := tau a ^ s

lemma smooth (ha : 0 < tau a) (s : ℝ) : ContDiffAt ℝ ∞ (power s) a :=
  (tau_smooth k).contDiffAt.rpow_const_of_ne ha.ne'

lemma first (ha : 0 < tau a) (s : ℝ) (i : Fin (k+1)) :
    D (power s) (standard i) a =
      if i = Fin.last k then s * power (s-1) a else 0 := by
  have h : HasFDerivAt tau (heightL k) a := by
    simpa only [show tau (N := k+1) = heightL k from (funext heightL_apply).symm]
      using (heightL k).hasFDerivAt (x := a)
  unfold power
  rw [D,(h.rpow_const (p := s) (Or.inl ha.ne')).fderiv]
  simp [smul_apply,standard,heightL,eq_comm]

lemma lap (ha : 0 < tau a) (s : ℝ) :
    Lap (power s) a = s * (s-1) * power (s-2) a := by
  rw [Up.lap_d ((smooth ha s).of_le (by simp)),Finset.sum_eq_single (Fin.last k)]
  · have he : D (power s) (standard (Fin.last k)) =ᶠ[𝓝 a] fun x => s * power (s-1) x := by
      filter_upwards [(tau_smooth k).continuous.continuousAt.eventually (lt_mem_nhds ha)] with x hx
      simp [first hx]
    have hd := (smooth ha (s-1)).differentiableAt (by simp)
    rw [D,he.fderiv_eq,fderiv_const_mul hd,smul_apply,smul_eq_mul,
      ← show D (power (s-1)) (standard (Fin.last k)) a =
        fderiv ℝ (power (s-1)) a (standard (Fin.last k)) from rfl,first ha,ite_eq_left rfl,
      show s - 1 - 1 = s-2 by ring, mul_assoc]
  · intro i _ hi
    have he : D (power s) (standard i) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
      filter_upwards [(tau_smooth k).continuous.continuousAt.eventually (lt_mem_nhds ha)] with x hx
      simp [first hx,hi]
    rw [D,he.fderiv_eq,fderiv_const_apply]
    rfl
  · simp

end Corner.FibreGauge
