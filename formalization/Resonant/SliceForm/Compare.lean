module
public import Resonant.SliceForm.Metric

@[expose] public noncomputable section
namespace Corner.SliceForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}
variable {X Y Z : ℝ → E N} {S : Line}

structure MetricBound (T : Collar d) (B : ℝ) : Prop where
  pos : 0 < B
  normal : ∀ y ∈ d.surface, ‖fderiv ℝ d.normal y‖ ≤ B
  base : ∀ x ∈ RefBuild.band d, ‖fderiv ℝ T.π x‖ ≤ B

lemma metric_bound (hd : Geometry d) (T : Collar d) : ∃ B, MetricBound T B := by
  obtain ⟨b,hb,hn⟩ := RefBuild.compact_upper hd.surface_compact
    (p := fun y => ‖fderiv ℝ d.normal y‖) (fun _ hy =>
      ((normal_reg hd hy).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt)
  obtain ⟨c,_,hp⟩ := RefBuild.compact_upper (RefBuild.band_compact hd)
    (p := fun x => ‖fderiv ℝ T.π x‖) (fun _ hx =>
      ((T.local_info _ (RefBuild.band_region T hx)).2.2.1.continuousAt_fderiv
        (by simp)).norm.continuousWithinAt)
  exact ⟨max b c,lt_max_of_lt_left hb,fun _ hy => (hn _ hy).trans (le_max_left ..),
    fun _ hx => (hp _ hx).trans (le_max_right ..)⟩

lemma dual_bound (hc : 0 ≤ c) (he : ∀ e : E N, |⟪x,e⟫| ≤ c * ‖e‖) : ‖x‖ ≤ c := by
  rcases (norm_nonneg x).eq_or_lt with hz|hz
  · exact hz.ge.trans hc
  apply le_of_mul_le_mul_right _ hz
  simpa [real_inner_self_eq_norm_sq,sq] using he x

lemma delta_bound (hd : Geometry d) (hb : MetricBound T B) (hy : y ∈ d.surface)
    (hu : ClassicalField d u) (hr : r ∈ window d) :
    ‖flat d y u r - physical d y u r‖ ≤ B * |r| * ‖physical d y u r‖ := by
  have hp := hb.pos
  apply dual_bound (by positivity)
  intro e
  rw [delta_inner hd hy hu hr,abs_mul]
  have he := ((fderiv ℝ d.normal y).le_opNorm (Corner.project d y e)).trans
    (mul_le_mul (hb.normal _ hy) (contract hd hy _) (norm_nonneg _) hp.le)
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))) (abs_nonneg _)).trans_eq (by ring)

lemma reverse_bound (hd : Geometry d) (hb : MetricBound T B) (hy : y ∈ d.surface)
    (hu : ClassicalField d u) (hr : r ∈ window d) :
    ‖physical d y u r‖ ≤ B * ‖flat d y u r‖ := by
  have hp := hb.pos
  apply dual_bound (by positivity)
  intro e
  rw [reverse_inner hd T hy hu hr]
  have he := ((fderiv ℝ T.π (d.atR y r)).le_opNorm e).trans
    (mul_le_mul_of_nonneg_right (hb.base _ (RefBuild.at_band hd T hy (abs_le.mpr hr)))
      (norm_nonneg _))
  exact ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))).trans_eq (by ring)

lemma forward_bound (hd : Geometry d) (hb : MetricBound T B) (hy : y ∈ d.surface)
    (hu : ClassicalField d u) (hr : r ∈ window d) :
    ‖flat d y u r‖ ≤ (1+B*d.r₀) * ‖gradient u (d.atR y r)‖ := by
  have hp := hb.pos
  have ht := hd.tube.1
  have he := (norm_le_norm_sub_add (flat d y u r) (physical d y u r)).trans
    (add_le_add (delta_bound hd hb hy hu hr) le_rfl)
  refine he.trans ?_
  rw [add_comm,← one_add_mul]
  exact mul_le_mul (by gcongr; exact abs_le.mpr hr) (contract hd hy _) (norm_nonneg _)
    (by positivity)



lemma metric_error (hd : Geometry d) (hb : MetricBound T B) (hy : y ∈ d.surface)
    (hψ : ClassicalField d ψ) (hu : ClassicalField d u) (hr : r ∈ window d) :
    ⟪flat d y ψ r,flat d y u r⟫ - ⟪physical d y ψ r,physical d y u r⟫ ≤
      B*(1+B) * |r| * ‖gradient ψ (d.atR y r)‖*‖flat d y u r‖ := by
  have hp := hb.pos
  have hf := delta_bound hd hb hy hψ hr
  have hg := (delta_bound hd hb hy hu hr).trans
    (mul_le_mul_of_nonneg_left (reverse_bound hd hb hy hu hr) (by positivity))
  have h₁ := (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg (flat d y u r)))
  have h₂ := (real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg (physical d y ψ r)))
  rw [inner_sub_left] at h₁
  rw [inner_sub_right] at h₂
  refine le_trans (b := B*(1+B) * |r| * ‖physical d y ψ r‖*‖flat d y u r‖)
    (by linarith only [h₁,h₂]) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (contract hd hy _) (by positivity)) (norm_nonneg _)


end Corner.SliceForm
