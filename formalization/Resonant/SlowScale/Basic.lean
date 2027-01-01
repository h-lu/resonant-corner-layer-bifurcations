module
public import Resonant.PairSlice.Approx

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

def Slow (R : Regime ι) (f : ι → ℝ) :=
  ∀ p > (0:ℝ), ∀ᶠ i in R.l, |f i| ≤ R.h i ^ (-p)

namespace Slow

lemma pull (hf : Slow R f) (ht : Tendsto i₀ S.l R.l) (he : ∀ i, S.h i = R.h (i₀ i)) :
    Slow S (fun i => f (i₀ i)) := by
  intro p hp
  filter_upwards [ht.eventually (hf p hp)] with i h
  rwa [he]

lemma cost (hf : Slow R f) : Cost R false f := by
  apply Cost.of_le (Rate.power R (-1))
  simpa only [Real.norm_eq_abs] using hf 1 one_pos

lemma mono (hf : Slow R f) (hg : ∀ᶠ i in R.l, |g i| ≤ |f i|) : Slow R g :=
  fun p hp => (hg.and (hf p hp)).mono fun _ h => h.1.trans h.2

lemma const (R : Regime ι) (a : ℝ) : Slow R (fun _ => a) := by
  intro p hp
  have h := (R.rpow hp).const_mul |a|
  rw [mul_zero] at h
  filter_upwards [h.eventually (Iic_mem_nhds zero_lt_one),R.pos] with i hi hs
  rwa [Real.rpow_neg hs.le,← one_div,le_div_iff₀ (by positivity)]

lemma mul (hf : Slow R f) (hg : Slow R g) : Slow R (fun i => f i * g i) := by
  intro p hp
  filter_upwards [hf _ (half_pos hp),hg _ (half_pos hp),R.pos] with i h h' hs
  rw [abs_mul]
  exact (mul_le_mul h h' (abs_nonneg _) (by positivity)).trans_eq
    (by rw [← Real.rpow_add hs,show -(p/2) + -(p/2) = -p by ring])

lemma add (hf : Slow R f) (hg : Slow R g) : Slow R (fun i => f i + g i) := by
  intro p hp
  have hh := half_pos hp
  filter_upwards [hf _ hh,hg _ hh,const R 2 _ hh,R.pos] with i h h' he hs
  refine (abs_add_le _ _).trans ((add_le_add h h').trans ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq
    (by rw [← Real.rpow_add hs,show -(p/2) + -(p/2) = -p by ring])

lemma pow (hf : Slow R f) (n : ℕ) : Slow R (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using const R 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma abs (hf : Slow R f) : Slow R (fun i => |f i|) :=
  hf.mono (Eventually.of_forall fun _ => (abs_abs _).le)

lemma sub (hf : Slow R f) (hg : Slow R g) : Slow R (fun i => f i - g i) :=
  (hf.abs.add hg.abs).mono (Eventually.of_forall fun _ =>
    (abs_sub _ _).trans (le_abs_self _))

end Slow

end Corner.SlowScale
