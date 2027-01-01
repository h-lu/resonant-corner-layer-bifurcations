module
public import Resonant.WaveDecay.Kernel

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

def envelope (n : ℕ) (d : ℝ) := 1/(1+d)^(n+1)

lemma decay {d B R : ℝ} (n : ℕ) (hd : 0 ≤ d) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hl : B ≤ R*d) (hh : d^(n+2) * B ≤ R*d) :
    B ≤ (2:ℝ)^(n+1)*R * envelope n d := by
  unfold envelope
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm B]
  rcases le_or_gt d 1 with h|h
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (hl.trans (mul_le_of_le_one_right hR h)) hB (by positivity)
  have he : d^(n+1) * B ≤ R := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans h)
    rwa [← mul_assoc,← pow_succ',mul_comm d R]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 1+d ≤ 2*d by linarith) (n+1)) hB).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem Region.decay_bound (H : Region F r) :
    ∃ K > 0, ∀ x ∈ closedBall (0:E n) r, ∀ y ∈ closedBall (0:E n) r,
      ∀ h > 0, |kernel F h x y| ≤ K*h * envelope n (‖x-y‖/h) := by
  obtain ⟨C,hC,h₀⟩ := H.power 0
  obtain ⟨D,hD,h₁⟩ := H.power (n+2)
  refine ⟨2^(n+1)*(C+D),by positivity,fun x hx y hy h hh => ?_⟩
  rw [mul_assoc ((2:ℝ)^_)]
  apply decay _ (by positivity) (abs_nonneg _) (by positivity)
  · rw [mul_assoc,mul_div_cancel₀ _ hh.ne']
    have ht := h₀ x hx y hy h hh
    rw [pow_zero,one_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (norm_nonneg _))
  rw [mul_assoc,mul_div_cancel₀ _ hh.ne']
  exact (h₁ x hx y hy h hh).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (norm_nonneg _))

lemma integrable_envelope (n : ℕ) :
    Integrable (fun v : E n => envelope n ‖v‖) volume := by
  have ht := integrable_one_add_norm (μ := (volume : Measure (E n))) (r := ((n+1:ℕ):ℝ))
    (by simp [E])
  refine ht.congr (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [envelope,Real.rpow_neg (by positivity),Real.rpow_natCast,one_div]

end Corner.WaveDecay
