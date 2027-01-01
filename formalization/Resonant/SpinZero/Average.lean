module
public import Resonant.SmallRoot.Plane
public import Resonant.SlowDemod.Along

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

lemma along (H : SlowDemod.Family v M L ψ c C)
    (hw : SlowDemod.Window R v M L c N (fun _ => 0)) (ha : 0 < a)
    (he : ∀ᶠ i in R.l, a ≤ R.h i * N i) (K : ℝ) :
    ∀ᶠ i in R.l, Bound M (R.h i) (ψ (R.h i) (N i) 0) (R.h i ^ K) := by
  obtain ⟨d,hd⟩ := exists_nat_gt K
  have hf := SlowDemod.slow H hw
  have hg := (hf.mul hf).source H.smooth
  have hh : ∀ᶠ i in R.l, a ≤ R.h i * ((3*N i:ℕ):ℝ) := by
    filter_upwards [he,R.pos] with i hi hp
    exact hi.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : N i ≤ 3*N i)) hp.le)
  obtain ⟨U,hU,h₁⟩ := estimate (N := N) hf.conjugate hg ha he d
  obtain ⟨V,hV,h₂⟩ := estimate (N := fun i => 3*N i) hf hg ha hh d
  filter_upwards [h₁,h₂,R.pos,R.down.eventually (CubicDecay.absorb (8*(U+V)) hd),
    R.down.eventually (Strip.valid H.smooth),SlowDemod.frames H hw] with i hu hv hp hb ht he'
  have hl := pow_nonneg hp.le d
  simp only [SlowDemod.envelope,SlowDemod.wave] at hu hv
  rw [← one,tone_cancel] at hu
  rw [← three,tone_cancel] at hv
  intro α hα
  apply le_trans _ hb
  rw [mul_assoc]
  exact real_bound ht he'.1 hα
    (hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU.le) hl))
    (hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV.le) hl))

structure Sample (L : Levels) where
  h : ℝ
  n : ℕ
  σ : Bool
  hit : |L h n 0 σ| ≤ h^9

def regime (L : Levels) : Regime (Sample L) :=
  ⟨comap Sample.h (𝓝[>] 0),Sample.h,tendsto_comap⟩

lemma oscillates (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) : SmallRoot.Oscillates M L ψ := by
  obtain ⟨c,C,H⟩ := SlowDemod.family hv hm ht hw
  let R := regime L
  have he := R.down.eventually (Quartic.momentum hv.a_pos hm hw one_pos)
  have hp : ∀ᶠ i in R.l, Real.sqrt (v.a/2) ≤ meridianK M i.h i.n ∧ High i.h i.n := by
    filter_upwards [he,R.scale] with i hi hs
    apply hi i.n i.σ
    rw [one_mul]
    exact i.hit.trans (by simpa only [R,regime,pow_one] using
      pow_le_pow_of_le_one hs.1.le hs.2 (by decide : 1 ≤ 9))
  have hn : SlowDemod.Window R v M L c Sample.n (fun _ => 0) := by
    filter_upwards [hp,R.down.eventually (Azimuth.small_pow (k := 9) (by decide) H.pos)]
      with i hi hg
    exact ⟨Quartic.zero_near (i.hit.trans hg.le),hi.2⟩
  have hb : ∀ᶠ i in R.l, Real.sqrt (v.a/2)/M.ρ ≤ R.h i * i.n := by
    filter_upwards [hp] with i hi
    rw [div_le_iff₀ hm.1]
    exact hi.1.trans_eq (by change i.h*M.ρ*i.n = i.h*i.n*M.ρ; ring)
  intro K
  have ha := div_pos (Real.sqrt_pos.mpr (half_pos hv.a_pos)) hm.1
  filter_upwards [eventually_comap.mp (along H hn ha hb K)] with h hh n σ he'
  exact hh ⟨h,n,σ,he'⟩ rfl

end Corner.SpinZero
