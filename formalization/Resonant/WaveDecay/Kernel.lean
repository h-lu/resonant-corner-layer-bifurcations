module
public import Resonant.WaveDecay.Uniform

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

def kernel (F : Phase A) (h : ℝ) (x y : E n) :=
  ∫ p, error F ((x,y),p) * Real.cos (⟪x-y,F.mixed ((x,y),p)⟫ / h)

lemma iterate (hg : Good F a.1) (k : ℕ) (h : ℝ) :
    (⟪a.1.1-a.1.2,a.2⟫/h)^k * kernel F h a.1.1 a.1.2 =
      ∫ p, wave F a k h (k*(Real.pi/2)) p := by
  induction k with
  | zero => simp [kernel,wave,angle,result]
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih,recursion hg,Nat.cast_succ,add_mul,one_mul]

namespace Region
variable (H : Region F r)
include H

lemma uniform (k : ℕ) :
    ∃ C > 0, ∀ x ∈ closedBall (0:E n) r, ∀ y ∈ closedBall (0:E n) r,
      ∀ v : E n, ‖v‖ ≤ 1 → ∀ h θ, |∫ p, wave F ((x,y),v) k h θ p| ≤ C*‖x-y‖ := by
  obtain ⟨K,hK,he⟩ := H.estimate k
  let D := closedBall (0:E n) 3
  refine ⟨K * volume.real D+1,by positivity,fun x hx y hy v hv h θ => ?_⟩
  let a : Param n := ((x,y),v)
  have hf (p) (hp : p ∉ D) : wave F a k h θ p = 0 := by
    have hp' : 3 < ‖p‖ := by simpa [D] using hp
    rw [wave,away F a hp' k,zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf,← Real.norm_eq_abs]
  have hb (p) (hp : p ∈ D) : ‖wave F a k h θ p‖ ≤ K*‖x-y‖ := by
    rw [Real.norm_eq_abs,wave,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (he _ hx _ hy v hv p (by simpa [D] using hp))
  refine (norm_setIntegral_le_of_norm_le_const
    (show volume D < ⊤ from (isCompact_closedBall ..).measure_lt_top) hb).trans ?_
  linarith [norm_nonneg (x-y)]

lemma power (k : ℕ) : ∃ C > 0, ∀ x ∈ closedBall (0:E n) r, ∀ y ∈ closedBall (0:E n) r,
    ∀ h > 0, (‖x-y‖/h)^k * |kernel F h x y| ≤ C*‖x-y‖ := by
  obtain ⟨C,hC,he⟩ := H.uniform k
  refine ⟨C,hC,fun x hx y hy h hh => ?_⟩
  let v := ‖x-y‖⁻¹ • (x-y)
  have hv : ‖v‖ ≤ 1 := by
    by_cases ho : x-y = 0
    · simp [v,ho]
    simp [v,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ho)]
  have hm : ⟪x-y,v⟫ = ‖x-y‖ := by
    by_cases ho : x-y = 0
    · simp [ho]
    rw [show v = ‖x-y‖⁻¹ • (x-y) from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
      ← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ho),one_mul]
  have ht := iterate (a := ((x,y),v)) (H.pair hx hy) k h
  dsimp only at ht
  rw [hm] at ht
  rw [← abs_of_nonneg (show 0 ≤ (‖x-y‖/h)^k by positivity),← abs_mul,ht]
  exact he x hx y hy v hv h _

end Region

end Corner.WaveDecay
