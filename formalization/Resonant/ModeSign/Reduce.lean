module
public import Resonant.ModeSign.Sector
public import Resonant.ModePolar.Quartic

@[expose] public noncomputable section
namespace Corner.ModeSign
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ModeTrial (density Moments limitB limitC)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {S : Meridian.Scale}
  {a b c r s h t x y z d l ε u w : ℝ} {J₀ : Line}
open ModeGap (Setting Track)
open ModeProduct (coeffB coeffC)
open Away (Regime)
variable {ι : Type} {R : Regime ι} {N P : ι → ℕ} {K : Set ℝ}
  {X Y Z : ι → ℝ}

def Safe (c h b x : ℝ) := c*h^8 ≤ |b+x| ∧ c*h^8 ≤ |b-x|

def Poles (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∃ c > 0, ∀ (R : Regime ℕ) [R.l.NeBot] (N P : ℕ → ℕ) (s : ℝ),
    ModeGap.Along R L N P → Track R v M N P s → (s = 1/4 ∨ s = 3/4) →
      ∀ᶠ i in R.l, Safe c (R.h i) (coeffB v M ψ (R.h i) (N i) (P i))
        (coeffC v M ψ (R.h i) (N i) (P i))

lemma safe (D : Setting v S M L ψ) (h : ModeGap.Along R L N P)
    (hs : Track R v M N P s) (h₁ : s ≠ 1/4) (h₂ : s ≠ 3/4) (c : ℝ) :
    ∀ᶠ i in R.l, Safe c (R.h i) (coeffB v M ψ (R.h i) (N i) (P i))
      (coeffC v M ψ (R.h i) (N i) (P i)) := by
  obtain ⟨J₀,H⟩ := law D.cal D.smooth
  have hx := ModeTrial.self_limit D h hs H.star
  have hy := ModeTrial.joint_limit D h hs h₁ h₂ H.moments
  have ht := (R.zero.pow 8).const_mul c
  rw [zero_pow (by decide),mul_zero] at ht
  obtain ⟨ha,hb⟩ := H.nonzero hs.interval h₁ h₂
  have hu := ht.eventually_lt ((hx.add hy).abs) (abs_pos.mpr ha)
  have hw := ht.eventually_lt ((hx.sub hy).abs) (abs_pos.mpr hb)
  exact (hu.and hw).mono fun _ hi => ⟨hi.1.le,hi.2.le⟩

lemma interaction (D : Setting v S M L ψ) (hp : Poles v M L ψ) :
    Interaction v M L ψ := by
  obtain ⟨b,hb,_⟩ := Quartic.bstar D.cal D.smooth
  obtain ⟨c,hc,hp⟩ := hp
  refine ⟨b,hb,c,hc,coeffB v M ψ,coeffC v M ψ,?_,ModeTrial.convergence D hb,
    ModePolar.quartic_law D,sector D⟩
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      Safe c h (coeffB v M ψ h n m) (coeffC v M ψ h n m) := by
    apply ModeGap.all_centers D
    intro R _ N P s h hs
    by_cases he : s = 1/4 ∨ s = 3/4
    · exact hp R N P s h hs he
    push Not at he
    exact safe D h hs he.1 he.2 c
  filter_upwards [ModeProduct.centers D,hh] with h hi hj n m hnm
  exact ⟨hi _ _ hnm,hj _ _ hnm⟩

lemma neighborhoods (hδ : 0 < d) (hc : 0 < c)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      let x := meridianK M h n ^ 2/v.a
      (|x-1/4| < d ∨ |x-3/4| < d) →
      Safe c h (coeffB v M ψ h n m) (coeffC v M ψ h n m)) (ha : 0 < v.a) :
    Poles v M L ψ := by
  refine ⟨c,hc,?_⟩
  intro R _ N P s h hs ht
  filter_upwards [R.down.eventually he,h,Metric.tendsto_nhds.mp (hs.ratio ha) d hδ]
    with i hi hj hk
  apply hi _ _ hj
  rw [Real.dist_eq] at hk
  rcases ht with rfl|rfl
  · exact Or.inl hk
  exact Or.inr hk

end Corner.ModeSign
