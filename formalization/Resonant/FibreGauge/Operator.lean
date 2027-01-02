module
public import Resonant.FibreGauge.Power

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

def factor (j : ℕ) (s : ℝ) := s ^ (-(j:ℝ)/2)

def gain (j : ℕ) (a : E (k+1)) := factor j (tau a)

def extra (j : ℕ) (a : E (k+1)) := (j:ℝ) * (j - 2 : ℝ) / 4 / tau a ^ 2

lemma pos (j : ℕ) (ha : 0 < tau a) : 0 < gain j a := Real.rpow_pos_of_pos ha _

lemma square (j : ℕ) (ha : 0 < tau a) : gain j a ^ 2 * tau a ^ j = 1 := by
  rw [gain,factor,pow_two,← Real.rpow_add ha,← Real.rpow_natCast,← Real.rpow_add ha,
    show -(j:ℝ)/2 + -(j:ℝ)/2 + j = 0 by ring,Real.rpow_zero]

lemma gain_smooth (j : ℕ) (ha : 0 < tau a) : ContDiffAt ℝ ∞ (gain j) a :=
  smooth ha _

lemma extra_smooth (j : ℕ) (ha : 0 < tau a) : ContDiffAt ℝ ∞ (extra j) a :=
  contDiffAt_const.div ((tau_smooth k).contDiffAt.pow 2) (pow_ne_zero _ ha.ne')

lemma shift (ha : 0 < tau a) (s : ℝ) (n : ℕ) :
    power (s-n) a = power s a / tau a ^ n := by
  rw [power,power,Real.rpow_sub ha,Real.rpow_natCast]

lemma lap_mul (ha : 0 < tau a) (hp : ContDiffAt ℝ 2 p a) (s : ℝ) :
    Lap (fun b => power s b * p b) a =
      s * (s-1) * (power s a / tau a ^ 2) * p a + power s a * Lap p a +
      2 * (s * (power s a / tau a)) * D p (standard (Fin.last k)) a := by
  have h₁ := shift ha s 1
  have h₂ := shift ha s 2
  norm_num at h₁ h₂
  rw [Up.lap_product ((smooth ha s).of_le (by simp)) hp,lap ha,h₂,
    Finset.sum_eq_single (Fin.last k)]
  · simp [first ha,h₁]
  · intro i _ hi
    simp [first ha,hi]
  · simp

theorem conjugate (j : ℕ) (ha : 0 < tau a) (hp : ContDiffAt ℝ 2 p a) :
    Rotation.weighted j (fun b => gain j b * p b) a =
      gain j a * (Lap p a - extra j a * p a) := by
  change Rotation.weighted j (fun b => power (-(j:ℝ)/2) b * p b) a = _
  have h₁ := shift ha (-(j:ℝ)/2) 1
  norm_num at h₁
  rw [Rotation.weighted,lap_mul ha hp]
  change _ + _ * D (fun b => power (-(j:ℝ)/2) b * p b) (standard (Fin.last k)) a = _
  rw [show ∀ f g : Field (k+1), ∀ i : Fin (k+1),
        DifferentiableAt ℝ f a → DifferentiableAt ℝ g a →
          D (fun b => f b * g b) (standard i) a =
            D f (standard i) a * g a + f a * D g (standard i) a
        from fun _ _ i hf hg => UC.d_mul i hf hg]
  · rw [first ha,ite_eq_left rfl,h₁,extra]
    change _ = power (-(j:ℝ)/2) a * _
    field_simp
    ring
  · exact (smooth ha _).differentiableAt (by simp)
  · exact hp.differentiableAt (by decide)

end Corner.FibreGauge
