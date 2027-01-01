module
public import Resonant.Isolate.Potential
public import Resonant.Isolate.Simple

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}

lemma reduced_flat (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (ht : Cost R true τ) (I : ι → ℕ) :
    Cost R true (fun i =>
      reduced B U (I i) (timeH (R.h i) (τ i)) - reduced B U (I i) (R.h i)) := by
  refine Cost.of_le (potential_flat hs he hw ht) ?_
  filter_upwards [R.down.eventually (Ioo_mem_nhdsGT he),
    (time_down (flat_zero ht)).eventually (Ioo_mem_nhdsGT he)] with i hi hk
  rw [← dist_eq_norm,← dist_eq_norm]
  exact level_dist (hs _ hk) (hs _ hi) (I i)

lemma level_flat (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (ht : Cost R true τ) (hi : Cost R true (fun i => level B U (I i) (R.h i))) :
    Cost R true (fun i => level B U (I i) (timeH (R.h i) (τ i))) := by
  have h0 : Cost R true (fun i => reduced B U (I i) (R.h i)) := by
    simpa only [reduced,div_eq_mul_inv] using hi.mul (inv_sq R)
  have hh := (reduced_flat hs he hw ht I).add h0
  simp only [sub_add_cancel] at hh
  simp_rw [level_eq]
  exact hh.mul_left (from_move (flat_zero ht) (mul_time (move (flat_zero ht))))

lemma neighbor_point (hh : At B U h) (hk : At B U (timeH h t))
    (ha : 0 < a) (ht : 7/8 ≤ (Real.exp t)^2)
    (hp : ‖potential B U (timeH h t) - potential B U h‖ * h^2 < (1/8) * a)
    (hj : a ≤ |level B U j h|) :
    3*a/4 ≤ |level B U j (timeH h t)| := by
  have hl := level_dist hk hh j
  rw [Real.dist_eq,dist_eq_norm] at hl
  rw [level_eq,abs_mul,abs_of_nonneg (sq_nonneg _)] at hj ⊢
  have hr := (mul_le_mul_of_nonneg_right hl (sq_nonneg h)).trans_lt hp
  have hq := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub
    (reduced B U j h) (reduced B U j (timeH h t))) (sq_nonneg h)
  rw [abs_sub_comm] at hq
  have he : (timeH h t)^2 = (Real.exp t)^2*h^2 := by rw [timeH,mul_pow,mul_comm]
  rw [he,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
  linarith only [ha,hj,hr,hq]

lemma neighbors (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (ht : Cost R true τ) (L : ℝ) :
    ∀ᶠ i in R.l, ∀ j, R.h i ^ L ≤ |level B U j (R.h i)| →
      3 * R.h i ^ L / 4 ≤ |level B U j (timeH (R.h i) (τ i))| := by
  have hx := (flat_zero ht).rexp.pow 2
  have he₀ := hx.eventually (Ici_mem_nhds (show 7/8 < (Real.exp 0)^2 by norm_num))
  have hd := small (hu := (potential_flat hs he hw ht).smul (mul_time R)) L
    (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [he₀,hd,R.down.eventually (Ioo_mem_nhdsGT he),
    (time_down (flat_zero ht)).eventually (Ioo_mem_nhdsGT he)] with i h₁ h₂ hi hk j hj
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm] at h₂
  exact neighbor_point (hs _ hi) (hs _ hk) (Real.rpow_pos_of_pos hi.1 _) h₁ h₂ hj

end Corner.Isolate
