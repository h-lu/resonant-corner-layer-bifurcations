module
public import Resonant.SlowScale.Basic
public import Resonant.Germ.Powers

@[expose] public noncomputable section
namespace Corner.SlowScale
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}

def narrow (R : Regime ι) : Regime (ℝ × ι) where
  l := Germ.ordered R
  h := Germ.epsilon R
  down := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨flat_zero (Germ.epsilon_flat R),Germ.powers_iff.mpr
      (Eventually.of_forall fun _ => R.pos.mono fun _ h => Real.rpow_pos_of_pos h _)⟩

lemma narrow_iff {P : ℝ × ι → Prop} :
    (∀ᶠ i in (narrow R).l, P i) ↔ ∀ᶠ p : ℝ in atTop, ∀ᶠ j in R.l, P (p,j) := Iff.rfl

def error (R : Regime ι) (i : ℝ × ι) := R.h i.2 ^ (i.1*i.1)

lemma error_flat (R : Regime ι) : Cost (narrow R) true (error R) := by
  intro K
  apply narrow_iff.mpr
  filter_upwards [eventually_ge_atTop K,eventually_gt_atTop (0:ℝ)] with p hp hp'
  filter_upwards [R.scale] with i hi
  change ‖R.h i ^ (p*p)‖ ≤ (R.h i ^ p)^K
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hi.1.le _),← Real.rpow_mul hi.1.le]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 (by gcongr)

lemma rebase (hf : Cost R false f) : Slow (narrow R) (fun i => f i.2) := by
  obtain ⟨c,hc,e,he⟩ := (show Variation.Growth _ _ _ from hf)
  intro d hd
  apply narrow_iff.mpr
  filter_upwards [eventually_gt_atTop (-e/d)] with p hp
  have hu : 0 < e + p*d := by linarith [(div_lt_iff₀ hd).mp hp]
  have hh := (R.rpow hu).const_mul c
  rw [mul_zero] at hh
  filter_upwards [he,hh.eventually (Iic_mem_nhds zero_lt_one),R.pos] with i hi hh' hs
  change |f i| ≤ (R.h i ^ p)^(-d)
  rw [Real.norm_eq_abs] at hi
  apply hi.2.trans
  rw [← Real.rpow_mul hs.le,mul_neg,Real.rpow_neg hs.le,← one_div,le_div_iff₀ (by positivity),
    mul_assoc,← Real.rpow_add hs]
  exact hh'

lemma slow_bound (ha : 0 < a) (he : Cost R true f) :
    ∀ᶠ i in R.l, |f i| < a * R.h i := by
  simpa only [Real.norm_eq_abs,Real.rpow_one] using Isolate.small he 1 ha

lemma Slow.vanish (hf : Slow R f) : Tendsto (fun i => R.h i * f i) R.l (𝓝 0) := by
  apply squeeze_zero_norm' _ (R.rpow (half_pos one_pos))
  filter_upwards [R.pos,hf _ (half_pos one_pos)] with i hi hh
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hi]
  refine (mul_le_mul_of_nonneg_left hh hi.le).trans_eq ?_
  conv_lhs => lhs; rw [← Real.rpow_one (R.h i)]
  rw [← Real.rpow_add hi]
  norm_num

lemma Slow.small (hf : Slow R f) (ha : 0 < a) :
    ∀ᶠ i in R.l, R.h i * f i < a :=
  hf.vanish.eventually (gt_mem_nhds ha)

end Corner.SlowScale
