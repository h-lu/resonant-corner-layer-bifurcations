module
public import Resonant.LevelDrift.Speed

@[expose] public noncomputable section
namespace Corner.LevelDrift
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}

variable {H T U E : ℝ}

open Away
variable {ι : Type} {R : Regime ι} {τ₁ μ₁ : ι → ℝ} {n₁ m₁ : ι → ℕ} {σ₁ : ι → Bool}
  {F : Line}
variable {j₁ d₁ : ι → ℕ}
open RankOne (across range_fst over_iff)
open Isolate (move)

def Short (R : Regime ι) (τ₁ : ι → ℝ) := ∀ᶠ i in R.l, |τ₁ i| ≤ R.h i ^ 9

lemma Short.small (ht : Short R τ₁) : Tendsto τ₁ R.l (𝓝 0) := by
  unfold Short at ht
  apply squeeze_zero_norm' ht
  simpa using R.zero.pow 9

lemma back (hw : Waves v M L ψ) (ht : Short R τ₁)
    (ha : ∀ᶠ i in R.l, admissible M (m₁ i))
    (hl : ∀ᶠ i in R.l, |L (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) (σ₁ i)| ≤ 2*R.h i^9) :
    ∀ᶠ i in R.l, |L (R.h i) (n₁ i) (m₁ i) (σ₁ i)| ≤ R.h i^8 := by
  have hh : Tendsto (fun i => L (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) (σ₁ i)) R.l (𝓝 0) := by
    apply squeeze_zero_norm' hl
    simpa using (R.zero.pow 9).const_mul 2
  have hp := (R.zero.const_mul (3 + |2*v.a|))
  rw [mul_zero] at hp
  filter_upwards [ht,hl,speed hw ht.small ha hh one_pos,hp.eventually (Iic_mem_nhds zero_lt_one)]
    with i hi hu hs he
  have h := hs (σ₁ i)
  have h' := mul_le_mul_of_nonneg_right (show (3+|2*v.a|)*R.h i ≤ 1 from he)
    (show 0 ≤ R.h i ^ 8 by positivity)
  have hx := abs_le.mp h
  have hy := abs_le.mp hu
  have hz := abs_le.mp (show |2*v.a*τ₁ i| ≤ |2*v.a| * R.h i ^ 9 by
    rw [abs_mul]; gcongr)
  rw [abs_le]
  constructor <;> linarith

lemma label (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hs : MeanWindow.Separate v M) (ht : Short R τ₁)
    (hc : ∀ᶠ i in R.l, MeanWindow.Center M L (R.h i) (n₁ i) (m₁ i))
    (ha : ∀ᶠ i in R.l, admissible M (d₁ i))
    (hl : ∀ᶠ i in R.l, |L (timeH (R.h i) (τ₁ i)) (j₁ i) (d₁ i) (σ₁ i)| ≤ 2*R.h i^9) :
    ∀ᶠ i in R.l, j₁ i = n₁ i ∧ d₁ i = m₁ i := by
  filter_upwards [ha,hc,back hw ht ha hl,R.down.eventually (MeanWindow.pairs hv hm hw hs),
    R.down.eventually (Azimuth.exact_levels hv hm hw.1),
    R.zero.eventually (gt_mem_nhds zero_lt_one),R.pos] with i hi ho hx hp he hh hh'
  have H := hp _ _ ho
  have hd := (H.exclude hh hi (he.ordered _ _ _).1.choose_spec hx).1
  rw [hd] at hx
  exact ⟨H.pair_only _ _ (hx.trans (pow_le_pow_of_le_one hh'.le hh.le (by decide))),hd⟩

end Corner.LevelDrift
