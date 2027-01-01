module
public import Resonant.ModeSign.Signs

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

lemma signs (H : Law v M J₀) (hs : s ∈ Icc (0:ℝ) 1)
    (h₁ : s ≠ 1/4) (h₂ : s ≠ 3/4)
    (hx : Tendsto X R.l (𝓝 s)) (hy : Tendsto Y R.l (𝓝 (limitB M J₀)))
    (hz : Tendsto Z R.l (𝓝 (limitC M J₀ s))) :
    ∀ᶠ i in R.l, SectorSign (X i) (Y i) (Z i) := by
  by_cases h : s < 1/4 ∨ 3/4 < s
  · have h₃ := (show 0 < 3 * limitB M J₀ by have := H.pos; positivity).trans_le (H.outer hs h)
    have hu : ∀ᶠ i in R.l, X i < 1/4 ∨ 3/4 < X i := by
      rcases h with h|h
      · exact (hx.eventually (gt_mem_nhds h)).mono fun _ hh => Or.inl hh
      exact (hx.eventually (lt_mem_nhds h)).mono fun _ hh => Or.inr hh
    filter_upwards [hu,(hy.add hz).eventually (lt_mem_nhds h₃)] with i hi hj
    refine ⟨fun _ => hj,fun ho hp => ?_⟩
    rcases hi with hi|hi <;> linarith
  push Not at h
  have ht := H.inner (lt_of_le_of_ne h.1 h₁.symm) (lt_of_le_of_ne h.2 h₂)
  filter_upwards [hx.eventually (lt_mem_nhds (lt_of_le_of_ne h.1 h₁.symm)),
    hx.eventually (gt_mem_nhds (lt_of_le_of_ne h.2 h₂)),
    (hy.add hz).eventually (gt_mem_nhds ht)] with i hi hj hk
  refine ⟨?_,fun _ _ => hk⟩
  rintro (ho|ho)
  · exact False.elim ((not_lt_of_ge hi.le) ho)
  · exact False.elim ((not_lt_of_ge hj.le) ho)

lemma sector (D : Setting v S M L ψ) :
    ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo 0 1 \ {1/4,3/4} →
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
        let s := (meridianK M h n)^2/v.a
        s ∈ K → SectorSign s (coeffB v M ψ h n m) (coeffC v M ψ h n m) := by
  intro K hk hK
  obtain ⟨J₀,H⟩ := law D.cal D.smooth
  apply ModeGap.all_centers D
  intro R _ N P s h hs
  have hx := hs.ratio D.cal.a_pos
  by_cases ht : s ∈ K
  · have h₁ : s ≠ 1/4 := fun he => (hK ht).2 (Or.inl he)
    have h₂ : s ≠ 3/4 := fun he => (hK ht).2 (Or.inr he)
    exact (signs H hs.interval h₁ h₂ hx (ModeTrial.self_limit D h hs H.star)
      (ModeTrial.joint_limit D h hs h₁ h₂ H.moments)).mono fun _ hi _ => hi
  exact (hx.eventually (hk.isClosed.isOpen_compl.mem_nhds ht)).mono fun _ hi hq =>
    False.elim (hi hq)

end Corner.ModeSign
