module
public import Resonant.Concentration.Peaks

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}

lemma Growth.mono (hg : Growth d h φ M x) (hm : M ≤ L) : Growth d h φ L x :=
  fun z hz => (hg z hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (price_pos _).le) (abs_nonneg _))

lemma first (hd : Geometry d) (hf : ClassicalField d φ) (hh : 0 < h)
    (hy : y ∈ d.closed) (hp : φ y ≠ 0) :
    ∃ x ∈ d.closed, φ x ≠ 0 ∧ price (offset h y x) * |φ y| ≤ |φ x| ∧
      Growth d h φ (cost N 1) x := by
  have hc : ContinuousOn (fun z => |φ z| / price (offset h y z)) d.closed :=
    (cont hf).abs.div (price_cont.comp (show Continuous (offset h y) by
      unfold offset; fun_prop)).continuousOn (fun _ _ => (price_pos _).ne')
  obtain ⟨x,hx,hm⟩ := hd.compact.exists_isMaxOn ⟨y,hy⟩ hc
  have h₁ : |φ y| / price (offset h y y) ≤ |φ x| / price (offset h y x) := hm hy
  rw [show offset h y y = 0 by simp [offset],price_zero,div_one,
    le_div_iff₀ (price_pos _),mul_comm] at h₁
  refine ⟨x,hx,abs_pos.mp ((mul_pos (price_pos _) (abs_pos.mpr hp)).trans_le h₁),h₁,?_⟩
  intro z hz
  have hs : |φ (x+h • z)| / price (offset h y (x+h • z)) ≤
      |φ x| / price (offset h y x) := hm hz
  rw [step hh,div_le_div_iff₀ (price_pos _) (price_pos _)] at hs
  apply le_of_mul_le_mul_right _ (price_pos (offset h y x))
  exact hs.trans ((mul_le_mul_of_nonneg_left (price_add ..) (abs_nonneg _)).trans_eq (by ring))

lemma Growth.shift (hg : Growth d h φ M x) (hM : 0 < M) (hz : ‖z‖ ≤ 1)
    (he : |φ x| ≤ |φ (x+h • z)|) :
    Growth d h φ (M*(cost N 1 * cost N 1)) (x+h • z) := by
  intro w hw
  rw [add_assoc,← smul_add] at hw ⊢
  have hp := price_step hz w
  rw [add_comm w z] at hp
  refine (hg _ hw).trans (mul_le_mul ?_ he (abs_nonneg _) (by
    have := cost_pos N 1; have := price_pos w; positivity))
  exact (mul_le_mul_of_nonneg_left hp hM.le).trans_eq (by ring)

lemma remote (hd : Geometry d) (hr : 0 < r) :
    ∃ M > 0, ∀ h > 0, ∀ x ∈ d.closed, ∀ y ∈ d.closed, r ≤ dist x y →
      ∀ z ∈ d.closed, price (offset h y z) ≤ M * price (offset h y x) := by
  obtain ⟨L,hL⟩ := Metric.isBounded_iff.mp hd.compact.isBounded
  let B := |L|/r
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨cost N B,cost_pos ..,fun h _hh x hx y hy he z hz => ?_⟩
  have ht : ‖offset h y z‖ ≤ B * ‖offset h y x‖ := by
    rw [offset,offset,norm_smul,norm_smul,← dist_eq_norm,← dist_eq_norm,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact ((hL hz hy).trans (le_abs_self _)).trans
      ((div_mul_cancel₀ |L| hr.ne').ge.trans (mul_le_mul_of_nonneg_left he hb))
  unfold price cost
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,sq_nonneg B,
    sq_nonneg ‖offset h y x‖]

end Corner.Concentration
