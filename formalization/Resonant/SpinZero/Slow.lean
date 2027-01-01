module
public import Resonant.SpinZero.Average
public import Resonant.SlowWindow.Result

@[expose] public noncomputable section
namespace Corner.SpinZero
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}

lemma center (ht : M.toroidal = true) (hw : Waves v M L ψ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (n m : ℕ) σ, (n:ℝ) ≤ (h/2)^(-1/3:ℝ) →
      |L h n m σ| ≤ h^9 → |SlowSpan.center v h m| ≤ h/2 := by
  obtain ⟨C,_,he⟩ := Azimuth.band ht hw
  let M' := {M with ρ := 2*M.ρ}
  have hz : Tendsto (fun h : ℝ => h/2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using Azimuth.small.div_const 2,
      eventually_mem_nhdsWithin.mono fun _ hh => half_pos hh⟩
  filter_upwards [he,hz.eventually (SlowSpan.frequency M'),SlowSpan.quarter C,
    Ioc_mem_nhdsGT one_pos] with h ha hf hc hh n m σ hn hh'
  have hb := (ha n m σ (Quartic.ninth hh hh')).trans hc
  have hl := hf n hn
  rw [show meridianK M' (h/2) n = meridianK M h n by simp only [meridianK,M']; ring] at hl
  rw [Centers.energy_eq,abs_le] at hb
  rw [SlowSpan.center,abs_le]
  constructor <;> linarith only [hb,hl,sq_nonneg (meridianK M h n),hh.1]

lemma low (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (hp : SlowSpan.Positive v M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (n m : ℕ) σ, 0 < m → (n:ℝ) ≤ (h/2)^(-1/3:ℝ) →
      |L h n m σ| ≤ h^9 → ∀ A, (0:ℝ) ∈ A → (∀ a ∈ A, |a| ≤ h^9) →
      ∀ ε ≥ (0:ℝ), BlockDegree.Ready v M h A ε := by
  obtain ⟨c,hc,hl⟩ := hp
  have hz := Azimuth.small.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 9))
  rw [Real.zero_rpow (by norm_num : (9:ℝ) ≠ 0)] at hz
  filter_upwards [hl,center ht hw,hz.eventually (gt_mem_nhds hc),
    BandRank.slices hw (fun _ => hs),hw.1,Strip.valid hm,SlowSpan.tiny]
    with h hi he hh hq ho hd hz n m σ hpos hn ha A hA hB ε hε
  obtain ⟨q,H⟩ := hq
  obtain ⟨u,hu⟩ := (ho n m σ).1
  have eq := H.only m (.inl ht) _ (Quartic.ninth H.small ha) u hu
  subst q
  have gap (j : ℕ) (hj : j ≠ m) : Quartic.Gap v M h j :=
    fun _ f hf => lt_of_not_ge fun hg => hj (H.only _ (.inl ht) _ hg f hf)
  have hg : Quartic.Allowed v M h m := ⟨hv,hd,gap 0 (by omega),gap (2*m) (by omega)⟩
  obtain ⟨S,hS⟩ := Meridian.scale hv.1
  apply SmallRoot.positive ⟨S,hS,fun _ => hg.valid⟩ H hpos hB hA hε hg
  intro f hf h₀
  obtain ⟨Q,hQ,_⟩ := hg.real (Quartic.span_rapid hf)
  have hb := he n m σ hn ha
  exact ⟨Q,hQ,hh.le.trans (hi m hg hb f (SlowSpan.inclusion hb hz hf) h₀ Q hQ)⟩

end Corner.SpinZero
