module
public import Resonant.LogTail.Order

@[expose] public noncomputable section
namespace Corner.LogTail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster Away Isolate Locality
variable {N k n m : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {x y : E N}
    {f g u w φ : Field N} {U : Family N} {v : Normal} {β : Weight B}
    {a b c h r t s A C K L ε : ℝ} {ι : Type} {R : Regime ι}
    {Y : ι → Field N} {V : ι → X B} {ℓ : ι → ℝ}

def shifted (β : Weight B) (U : Family N) (h b : ℝ) (x : E N) :=
  Z B.d U h x - b / (β.field x)^2

lemma equation (ht : Crossing.At B U h) (hm : WMode B.d U β.field (density N) h b u)
    (hx : x ∈ B.d.closed) : h^2 * Lap u x = shifted β U h b x * u x := by
  let w := res B (classical_cont hm.1)
  have hw : Reduce.Realizes B u w := fun _ => rfl
  obtain ⟨A⟩ := Cluster.spectrum β ht.pos ht.field
  have he := action_real ht.pos ht.field A.base_eq hm.1 hw (A.eigen hm hw) ⟨x,hx⟩
  rw [ContinuousMap.mul_apply,β.den,ContinuousMap.smul_apply,smul_eq_mul,← hw] at he
  change P B.d h (U h) u x = 1/(β.field x)^2 * (b * u x) at he
  unfold P Lin at he
  rw [div_eq_iff ht.pos.ne'] at he
  unfold shifted Z
  have hh := ht.pos
  have hb := β.pos _ hx
  field_simp at he ⊢
  linarith

lemma peak (hf : Neutral B.d f) (ht : Crossing.At B U h)
    (hm : WMode B.d U β.field (density N) h b u)
    (hx : x ∈ B.d.closed) (hne : (f^k*u) x ≠ 0)
    (hp : ∀ y ∈ B.d.closed, |(f^k*u) y| ≤ |(f^k*u) x|) :
    (f x)^2 * shifted β U h b x ≤ h^2 * expense f k x := by
  have he := lap_critical hf.smooth.contDiffAt (hm.1.1 _ hx) (hf.critical B.ok hx hp)
  have hl := Zoom.peak_product B.ok hx ((hf.power k).times hm.1) hp
  have hi : h^2 * (f x)^2 * Lap (f^k*u) x =
      ((f x)^2 * shifted β U h b x - h^2 * expense f k x) * (f^k*u) x := by
    rw [mul_assoc,he,Pi.mul_apply,Pi.pow_apply]
    linear_combination f x ^ 2 * f x ^ k * equation ht hm hx
  rw [← sub_nonpos]
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero hne)
  rw [sq ((f^k*u) x),← mul_assoc,← hi,mul_assoc,mul_assoc,mul_comm (Lap _ _)]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hl)

lemma coercive (hl : L * ‖β.density‖ ≤ a) (hb : |b| ≤ L)
    (hx : x ∈ B.d.closed) (hz : 2*a ≤ Z B.d U h x) : a ≤ shifted β U h b x := by
  have he : b / (β.field x)^2 ≤ a := by
    rw [div_eq_mul_one_div,← show β.density ⟨x,hx⟩ = 1/(β.field x)^2 from β.den _]
    apply le_trans (le_abs_self _)
    rw [abs_mul,← Real.norm_eq_abs (β.density _)]
    exact (mul_le_mul hb (β.density.norm_coe_le_norm _) (norm_nonneg _) ((abs_nonneg _).trans hb)).trans hl
  unfold shifted
  linarith

end Corner.LogTail
