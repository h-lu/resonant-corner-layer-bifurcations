module
public import Resonant.PairResolvent.Norm

@[expose] public noncomputable section
namespace Corner.PairResolvent
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}
open PairContour (form)
variable {d E α β : ℝ}

lemma embedding (u : graph S.A) : ‖J S.A u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [graph_norm]
  linarith only [sq_nonneg ‖Meridian.Z S.A u‖,sq_nonneg ‖Meridian.X S.A u‖,
    sq_nonneg ‖Meridian.B S.A u‖]

lemma dual_norm (S : Scale) (e : Meridian.H) : ‖dual S e‖ ≤ ‖e‖ := by
  by_cases hz : dual S e = 0
  · rw [hz,norm_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  have he := norm_inner_le_norm (𝕜 := ℂ) (J S.A (dual S e)) e
  rw [← dual_pair,inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (dual S e),RCLike.ofReal_eq_complex_ofReal,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),sq] at he
  exact he.trans (mul_le_mul_of_nonneg_right (embedding _) (norm_nonneg _))

lemma adjoint (P : Problem S) (z : ℂ) (u w : graph S.A) :
    ⟪form P.T (star z) w,u⟫_ℂ = ⟪w,form P.T z u⟫_ℂ := by
  change ⟪P.T w - star z • dual S (J S.A w),u⟫_ℂ = _
  rw [inner_sub_left,inner_scale_left,P.symm,dual_pair',PairContour.form_pair,
    Complex.star_def,starRingEnd_self_apply]

lemma Gap.dual (hg : Gap R z δ) (hd : 0 < δ) (hl : Lower P.T α β) (ha : 0 < α)
    (he : form P.T z u = Meridian.dual S e) :
    ‖u‖ ≤ factor α (|β|+‖z‖) δ⁻¹ * ‖e‖ := by
  apply quadratic ha (by positivity) (norm_nonneg _) (norm_nonneg _) (hg.on_base hd he)
  have ht := hl.shift z u
  rw [he] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left (dual_norm S e) (norm_nonneg _)) le_rfl)

lemma Gap.general (hg : Gap R z δ) (hd : 0 < δ) (hl : Lower P.T α β) (ha : 0 < α)
    (u : graph S.A) : ‖J S.A u‖ ≤ factor α (|β|+‖z‖) δ⁻¹ * ‖form P.T z u‖ := by
  by_cases hz : u = 0
  · simp [hz]
  let w := (form P.T (star z)).inverse (Meridian.base S u)
  have hw : form P.T (star z) w = Meridian.dual S (J S.A u) :=
    ((hg.conj.inv hd).inverse_apply_eq.mp rfl).symm
  have ht := hg.conj.dual hd hl ha hw
  rw [Complex.star_def,Complex.norm_conj] at ht
  have he := norm_inner_le_norm (𝕜 := ℂ) w (form P.T z u)
  rw [← adjoint,hw,dual_pair',inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),sq] at he
  apply le_of_mul_le_mul_left _ (Meridian.norm_pos hz)
  rw [← mul_assoc,mul_comm ‖J S.A u‖ (factor ..)]
  exact he.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

def price (α b δ : ℝ) := factor α b (factor α b δ⁻¹)

theorem Gap.bound (hg : Gap R z δ) (hd : 0 < δ) (hl : Lower P.T α β) (ha : 0 < α) :
    ‖(form P.T z).inverse‖ ≤ price α (|β|+‖z‖) δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (positive ha (by positivity)).le
  intro f
  let u := (form P.T z).inverse f
  have he : form P.T z u = f := ((hg.inv hd).inverse_apply_eq.mp rfl).symm
  have hh := quadratic ha (by positivity) (norm_nonneg _) (norm_nonneg _)
    (hg.general hd hl ha u) (hl.shift z u)
  rw [he] at hh
  exact hh

end Corner.PairResolvent
