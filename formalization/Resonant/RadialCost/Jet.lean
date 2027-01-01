module
public import Resonant.RadialCost.Formula

@[expose] public noncomputable section
namespace Corner.RadialCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row connection)
open TangentCost (trial)
variable {P Q : ℝ} {F₀ : E N → Line}

structure Order (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (W : Coeff N) (L M h : ℝ) : Prop where
  exp : Expansion v d D U W
  lp : 0 < L
  mp : 0 < M
  growth : ∀ y ∈ d.surface, ∀ s, |W 1 y s| ≤ L*(1+s^2)
  jet : ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
    |jetError d U W 1 h y s| ≤ M*h^2*(Real.sqrt (1+s^2))^3

lemma order (hw : Expansion v d D U W) :
    ∃ L > 0, ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Order v d D U W L M h := by
  obtain ⟨L,hl,hL⟩ := hw.2.2.1 1
  obtain ⟨M,hm,hM⟩ := Locality.expansion0 hw 1
  refine ⟨L,hl,M,hm,hM.mono fun h hg => ⟨hw,hl,hm,?_,hg⟩⟩
  intro y hy s
  have ht := hL y hy s
  rwa [one_add_one_eq_two,Real.sq_sqrt (by positivity)] at ht

def radius (B t : ℝ) := 1 + (B*|t|)^2

lemma major (B : ℝ) (hb : 0 < B) : Major (radius B) :=
  (Major.const zero_le_one).add ((RayMoment.major hb).pow 2)

lemma radius_bound (hd : Geometry d) (hb : Scales d B) (hy : y ∈ d.surface) (t : ℝ) :
    1 + scaled d y t ^ 2 ≤ radius B t := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hb.arg hd hy t) 2
  rw [sq_abs] at hh
  exact add_le_add le_rfl hh

def center (d : Data N) (W : Coeff N) (y : E N) (t : ℝ) := 2 * W 1 y (scaled d y t)

lemma center_cont (hw : Expansion v d D U W) (hy : y ∈ d.surface) :
    Continuous (center d W y) := by
  refine continuous_const.mul ?_
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (hw.2.1 1 y hy (scaled d y t)).continuousAt.comp (f := fun s => (y,scaled d y s))
    (x := t) (continuousAt_const.prodMk_nhds (continuousAt_id.div_const _))

lemma center_le (hd : Geometry d) (hb : Scales d B) (hy : y ∈ d.surface)
    (ho : Order v d D U W L M h) (t : ℝ) :
    |center d W y t| ≤ 2 * L * radius B t := by
  rw [center,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((ho.growth _ hy _).trans
    (mul_le_mul_of_nonneg_left (radius_bound hd hb hy _) ho.lp.le)) (by norm_num)

lemma jet_eq (ho : Order v d D U W L M h) (hy : y ∈ d.surface) (hh : 0 < h) (t : ℝ) :
    defect v d D U h y (width d h y*t) - h * center d W y t =
      jetError d U W 1 h y (scaled d y t) := by
  rw [defect,width_mul,mul_div_cancel_left₀ _ hh.ne',center,jetError,Finset.sum_range_succ,
    Finset.sum_range_one,ho.exp.1 _ hy]
  ring

lemma near (hd : Geometry d) (hb : Scales d B) (hy : y ∈ d.surface)
    (ho : Order v d D U W L M h) (hh : 0 < h) (hs : |width d h y*t| ≤ Real.sqrt h) :
    |defect v d D U h y (width d h y*t) - h * center d W y t| ≤
      h^2 * (M * radius B t ^ 3) := by
  rw [jet_eq ho hy hh]
  rw [width_mul] at hs
  refine (ho.jet _ hy _ hs).trans ?_
  rw [mul_left_comm (h^2),← mul_assoc]
  have ht : Real.sqrt (1 + scaled d y t ^ 2) ≤ radius B t :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by decide)⟩).trans (radius_bound hd hb hy _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 3)
    (mul_nonneg ho.mp.le (sq_nonneg _))

end Corner.RadialCost
