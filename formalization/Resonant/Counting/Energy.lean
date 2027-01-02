module
public import Resonant.Physical.Green

@[expose] public noncomputable section
namespace Corner.Counting
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {A R K c a t : ℝ} {u z : E N} {S D : Set (E N)} {U : Family N}
    {f g φ : Field N} {n : ℕ}

open Physical

lemma test_mode (hd : Geometry d) (hh : 0 < h) (hm : Mode d h (U h) a φ)
    (hf : ∀ x ∈ d.closed, ContDiffAt ℝ 1 f x) :
    (∫ x in d.Ω, h^2 * ⟪gradient f x,gradient φ x⟫ + Z d U h x * f x * φ x) =
      a * Pairing d f φ := by
  have hw := forward hd hh (b := 1) (fun _ _ => contDiffAt_const)
    (fun _ _ => one_pos) (mode_iff.mp hm)
  obtain ⟨w,he⟩ := classical hd hf
  simpa [neumannForm,weighted,fieldJet,Pairing] using hw.2.2 _ he.sobolev

lemma normalized (hm : Mode d h f a φ) : (∫ x in d.Ω, φ x^2) = 1 := by
  simpa only [Pairing,sq] using hm.2.1

lemma cont (hf : ClassicalField d φ) : ContinuousOn φ d.closed :=
  fun x hx => (hf.1 x hx).continuousAt.continuousWithinAt

lemma grad (hf : ClassicalField d φ) : ContinuousOn (gradient φ) d.closed :=
  grad_cont fun x hx => (hf.1 x hx).of_le (by decide)

lemma int (hd : Geometry d) (hf : ContinuousOn f d.closed) : IntegrableOn f d.Ω :=
  (hf.integrableOn_compact hd.compact).mono_set subset_closure

lemma energy (hd : Geometry d) (hh : 0 < h) (hz : ContinuousOn (Z d U h) d.closed)
    (hm : Mode d h (U h) a φ) :
    h^2 * (∫ x in d.Ω, ‖gradient φ x‖^2) + (∫ x in d.Ω, Z d U h x * φ x^2) = a := by
  have he := test_mode hd hh hm (f := φ) (fun x hx => (hm.1.1 x hx).of_le (by decide))
  rw [hm.2.1,mul_one] at he
  erw [← integral_const_mul,← integral_add
    ((int hd ((grad hm.1).norm.pow 2)).const_mul _) (int hd (hz.mul ((cont hm.1).pow 2)))]
  simpa only [real_inner_self_eq_norm_sq,mul_assoc,sq,Pi.mul_apply] using he

structure Lower (d : Data N) (U : Family N) (c C h : ℝ) : Prop where
  geom : Geometry d
  pos : 0 < h
  small : 0 < c
  large : 0 < C
  potential : ContinuousOn (Z d U h) d.closed
  low : ∀ x ∈ d.closed, c * weight d h x - C ≤ Z d U h x

lemma lower (hd : Geometry d) (hs : SmoothN d U) (hw : Weights d U) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Lower d U c C h := by
  obtain ⟨c,hc,C,hC,hb⟩ := hw
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hs,hb,self_mem_nhdsWithin] with h ht hb hh
  refine ⟨hd,hh,hc,hC,?_,fun x hx => (hb x hx).1⟩
  intro x hx
  have hu : ContinuousAt (U h) x :=
    (ht.2 x hx).continuousAt.comp (f := fun y => (h,y))
      (continuousAt_const.prodMk_nhds continuousAt_id)
  exact ((continuousAt_const.mul (hu.sub (hd.mean_smooth _ hx).continuousAt)).div_const h).continuousWithinAt

lemma weight_cont (hd : Geometry d) (h : ℝ) : ContinuousOn (weight d h) d.closed :=
  fun _ hx => (continuousAt_const.add
    ((hd.gap_smooth _ hx).continuousAt.abs.div_const h)).continuousWithinAt

lemma weight_ge (hh : 0 < h) (d : Data N) (x : E N) : 1 ≤ weight d h x :=
  le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hh.le)

lemma Lower.estimates (s : Lower d U c C h) (ha : a ≤ 1) (hm : Mode d h (U h) a φ) :
    h^2 * (∫ x in d.Ω, ‖gradient φ x‖^2) ≤ C+1 ∧
    c * (∫ x in d.Ω, weight d h x * φ x^2) ≤ C+1 := by
  have he := energy s.geom s.pos s.potential hm
  have hf := (cont hm.1).pow 2
  have hi := (int s.geom ((weight_cont s.geom h).mul hf)).const_mul c
  have hj := (int s.geom hf).const_mul C
  have hk : Integrable (fun x => c * (weight d h x * φ x^2) - C * φ x^2)
      (volume.restrict d.Ω) := hi.sub hj
  have hl := setIntegral_mono_on hk (int s.geom (s.potential.mul hf)) s.geom.isOpen.measurableSet
    (fun x hx => by
      simpa only [sub_mul,mul_assoc,Pi.mul_apply,Pi.pow_apply] using
        mul_le_mul_of_nonneg_right (s.low x (subset_closure hx)) (sq_nonneg (φ x)))
  erw [integral_sub hi hj,integral_const_mul,integral_const_mul,normalized hm] at hl
  simp only [Pi.mul_apply,Pi.pow_apply] at hl
  have hp : 0 ≤ (∫ x in d.Ω, weight d h x * φ x^2) :=
    integral_nonneg fun x => mul_nonneg (zero_le_one.trans (weight_ge s.pos _ x)) (sq_nonneg _)
  have hq : 0 ≤ (∫ x in d.Ω, ‖gradient φ x‖^2) := integral_nonneg fun _ => sq_nonneg _
  constructor <;> linarith only [ha,he,hl,mul_nonneg s.small.le hp,mul_nonneg (sq_nonneg h) hq]


lemma Lower.mass (s : Lower d U c C h) (ha : a ≤ 1) (hm : Mode d h (U h) a φ)
    (hc : MeasurableSet D) (hu : D ⊆ d.Ω)
    (hout : ∀ x ∈ d.Ω, x ∉ D → 2*(C+1) ≤ c * weight d h x) :
    1/2 ≤ ∫ x in D, φ x^2 := by
  let f x := φ x^2
  let k := 2*(C+1)
  have hk : 0 < k := by have := s.large; unfold k; positivity
  have hf : IntegrableOn f d.Ω := int s.geom ((cont hm.1).pow 2)
  have hi : Integrable (fun x => c * (weight d h x * f x)) (volume.restrict d.Ω) :=
    (int s.geom ((weight_cont s.geom h).mul ((cont hm.1).pow 2))).const_mul c
  have hj : Integrable (fun x => k * D.indicator f x) (volume.restrict d.Ω) :=
    (Integrable.indicator hf hc).const_mul _
  have hsum : Integrable (fun x => k * D.indicator f x + c * (weight d h x * f x))
      (volume.restrict d.Ω) := hj.add hi
  have hl : (∫ x in d.Ω, k*f x) ≤
      ∫ x in d.Ω, k*D.indicator f x + c*(weight d h x * f x) := by
    apply setIntegral_mono_on (Integrable.const_mul hf k) hsum s.geom.isOpen.measurableSet
    intro x hx
    have hn : 0 ≤ f x := sq_nonneg _
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      exact le_add_of_nonneg_right (mul_nonneg s.small.le
        (mul_nonneg (zero_le_one.trans (weight_ge s.pos _ x)) hn))
    rw [indicator_of_notMem h,mul_zero,zero_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hout _ hx h) hn
  rw [integral_const_mul,integral_add hj hi,integral_const_mul,integral_const_mul,
    setIntegral_indicator hc,inter_eq_right.mpr hu] at hl
  unfold f at hl
  rw [normalized hm] at hl
  apply le_of_mul_le_mul_left _ hk
  unfold k at *
  linarith only [hl,(s.estimates ha hm).2]

end Corner.Counting
