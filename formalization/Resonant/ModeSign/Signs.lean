module
public import Resonant.ModeSign.Sum

@[expose] public noncomputable section
namespace Corner.ModeSign
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ModeTrial (density Moments limitB limitC)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {S : Meridian.Scale}
  {a b c r s h t x y z d l ε u w : ℝ} {J₀ : Line}

structure Law (v : Normal) (M : Cylinder) (J₀ : Line) : Prop where
  cal : Calibrated v
  smooth : ModelSmooth M
  moments : Moments v J₀
  star : Bstar v M (limitB M J₀)

lemma law (hv : Calibrated v) (hm : ModelSmooth M) : ∃ J₀, Law v M J₀ := by
  obtain ⟨_,J₀,hJ,_⟩ := cubicSign v hv
  obtain ⟨b,hb,_⟩ := Quartic.bstar hv hm
  obtain ⟨p,q,hp,hq,rfl,hb⟩ := hb
  have h₀ := hJ 0 le_rfl (by norm_num)
  have h₄ := hJ 4 (by norm_num) (by norm_num)
  rw [Quartic.moment_unique hv le_rfl (by norm_num) hp h₀,
    Quartic.moment_unique hv (by norm_num) (by norm_num) hq h₄] at hb
  exact ⟨J₀,hv,hm,hJ,_,_,h₀,h₄,rfl,hb⟩

lemma Law.pos (H : Law v M J₀) : 0 < limitB M J₀ := by
  obtain ⟨_,_,_,_,_,hp⟩ := H.star
  exact hp

lemma Law.density (H : Law v M J₀) : 0 < ModeTrial.density M := Quartic.average_positive H.smooth

lemma Law.four (H : Law v M J₀) : 0 < J₀ 4 := by
  have hp := H.pos
  rw [limitB,neg_mul,neg_pos] at hp
  have ht := neg_of_mul_neg_right hp H.density.le
  linarith only [ht,at_four H.cal H.moments]

lemma Law.outer (H : Law v M J₀) (hs : s ∈ Icc (0:ℝ) 1) (ht : s < 1/4 ∨ 3/4 < s) :
    3 * limitB M J₀ ≤ limitB M J₀ + limitC M J₀ s := by
  have he := mul_le_mul_of_nonneg_left (outer_sum H.cal H.moments hs ht) H.density.le
  unfold limitB limitC
  linarith only [he]

lemma Law.inner (H : Law v M J₀) (hs : 1/4 < s) (ht : s < 3/4) :
    limitB M J₀ + limitC M J₀ s < 0 := by
  have he := mul_nonneg H.density.le (inner_sum H.cal H.moments hs ht)
  unfold limitB limitC
  linarith only [he,mul_pos H.density H.four]

lemma Law.nonzero (H : Law v M J₀) (hs : s ∈ Icc (0:ℝ) 1)
    (h₁ : s ≠ 1/4) (h₂ : s ≠ 3/4) :
    limitB M J₀ + limitC M J₀ s ≠ 0 ∧ limitB M J₀ - limitC M J₀ s ≠ 0 := by
  rcases lt_or_gt_of_ne h₁ with h|h
  · have he := H.outer hs (.inl h)
    constructor <;> linarith only [he,H.pos]
  rcases lt_or_gt_of_ne h₂ with h'|h'
  · have he := H.inner h h'
    constructor <;> linarith only [he,H.pos]
  have he := H.outer hs (.inr h')
  constructor <;> linarith only [he,H.pos]

end Corner.ModeSign
