module
public import Resonant.Locality.Weighted
public import Resonant.Locality.Tube

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}


lemma mode_eq (hd : Geometry d) (hh : 0 < h) (hu : ClassicalField d (U h))
    (hm : Mode d h (U h) b u) (hx : x ∈ d.closed) :
    h^2 * Lap u x = (Z d U h x - b) * u x := by
  have he : P d h (U h) u x = b * u x := by
    apply Nonlinear.eq_closed hd (Reduce.cont_P ⟨d,hd⟩ h hu hm.1) (continuousOn_const.mul (Nonlinear.classical_cont hm.1)) _ hx
    exact (ae_restrict_mem hd.isOpen.measurableSet).mono fun z hz => hm.2.2 z hz
  rw [P,div_eq_iff hh.ne',Lin] at he
  rw [Z]
  field_simp
  linarith

lemma Neutral.peak (hf : Neutral d f) (hd : Geometry d) (hh : 0 < h) (hu : ClassicalField d (U h))
    (hm : Mode d h (U h) b u) (hx : x ∈ d.closed) (hne : (f^k*u) x ≠ 0)
    (hp : ∀ y ∈ d.closed, |(f^k*u) y| ≤ |(f^k*u) x|) :
    (f x)^2 * (Z d U h x - b) ≤ h^2 * expense f k x := by
  have he := lap_critical hf.smooth.contDiffAt (hm.1.1 _ hx) (hf.critical hd hx hp)
  have hl := peak_product hd hx ((hf.power k).times hm.1) hp
  have h₁ := mode_eq hd hh hu hm hx
  have hi : h^2 * (f x)^2 * Lap (f^k*u) x =
      ((f x)^2 * (Z d U h x - b) - h^2 * expense f k x) * (f^k*u) x := by
    rw [mul_assoc,he,Pi.mul_apply,Pi.pow_apply]
    linear_combination f x ^ 2 * f x ^ k * h₁
  rw [← sub_nonpos]
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero hne)
  rw [sq ((f^k*u) x),← mul_assoc,← hi,mul_assoc,mul_assoc,mul_comm (Lap _ _)]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hl)

lemma Neutral.bound (hf : Neutral d f) (hd : Geometry d) (k : ℕ) (ha : 0 < a) :
    ∃ C > 0, ∀ h > 0, ∀ U : Family N, ClassicalField d (U h) →
      (∀ x ∈ d.closed, Z d U h x ≤ 2*a → |f x| ≤ c*h) →
      ∀ b ≤ a, ∀ u, Mode d h (U h) b u → ∀ B ≥ 0, SupLE d u B →
        ∀ x ∈ d.closed, |f x|^k * |u x| ≤ (C*h)^k * B := by
  obtain ⟨L,hL⟩ := hd.compact.exists_bound_of_continuousOn
    (expense_cont hf.smooth k).continuousOn
  let C := |c| + Real.sqrt (L/a) + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro h hh U hU hz b hb u hm B hB hsup x hx
  obtain ⟨y,hy,hp⟩ := hd.compact.exists_isMaxOn ⟨x,hx⟩
    (Nonlinear.classical_cont ((hf.power k).times hm.1)).abs
  rw [← abs_pow,← abs_mul,← Pi.pow_apply,← Pi.mul_apply]
  refine le_trans (show _ ≤ |(f^k*u) y| from hp hx) ?_
  by_cases hn : (f^k*u) y = 0
  · rw [hn,abs_zero]; positivity
  have hi : |f y| ≤ C*h := by
    rcases le_or_gt (Z d U h y) (2*a) with hl|hl
    · exact (hz _ hy hl).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith [le_abs_self c,Real.sqrt_nonneg (L/a)]) hh.le)
    have he := hf.peak hd hh hU hm hy hn (fun _ h => hp h)
    have hu : expense f k y ≤ L := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL y hy)
    have ht : (|f y|/h)^2 ≤ L/a := by
      rw [div_pow,sq_abs,div_le_div_iff₀ (by positivity) ha]
      exact (mul_le_mul_of_nonneg_left (show a ≤ Z d U h y - b by linarith)
        (sq_nonneg _)).trans (he.trans (by rw [mul_comm L]; gcongr))
    have hl' := Real.le_sqrt_of_sq_le ht
    exact (div_le_iff₀ hh).mp (hl'.trans (by unfold C; linarith [abs_nonneg c]))
  rw [Pi.mul_apply,Pi.pow_apply,abs_mul,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hi _) (hsup _ hy) (abs_nonneg _) (by positivity)

end Corner.Locality
