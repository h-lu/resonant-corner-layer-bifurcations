module
public import Resonant.CubicDecay.Parts

@[expose] public noncomputable section
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}


open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma estimate (hf : Slow R F) (hg : Slow R G)
    (ha : 0 < a) (hn : ∀ᶠ i in R.l, a ≤ R.h i * N i) (d : ℕ) :
    ∃ C > 0, ∀ᶠ i in R.l, ‖osc (N i) (F i) (G i)‖ ≤ C * R.h i ^ d := by
  induction d generalizing F G with
  | zero =>
    obtain ⟨C,hC,hu⟩ := hf.base
    obtain ⟨D,hD,hv⟩ := hg.base
    refine ⟨C*D,by positivity,?_⟩
    filter_upwards [hu,hv] with i hi hj
    have he := Quartic.norm_bound (star_rapid hi.1) (tone_rapid hj.1 (N i))
    rw [wave_star,tone_norm] at he
    rw [pow_zero,mul_one]
    exact he.trans (mul_le_mul hi.2.1 hj.2.1 (Quartic.wave_nonneg _) hC.le)
  | succ d ih =>
    obtain ⟨C,hC,hu⟩ := ih hf.step hg
    obtain ⟨D,hD,hv⟩ := ih hf hg.step
    refine ⟨(C+D)/a,by positivity,?_⟩
    filter_upwards [hu,hv,hf.rapid,hg.rapid,hn,R.pos] with i hi hj h₁ h₂ h₀ hp
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
    refine (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((parts h₁ h₂ (N i)).trans (add_le_add hi hj)) hp.le).trans_eq
      (by ring)

lemma window (hm : ModelSmooth M)
    (q : WaveBounds.Point v M S L ψ c C) :
    Passage.low v / M.ρ ≤ q.h * q.n := by
  rw [div_le_iff₀ hm.1,mul_comm]
  exact q.window.band.1.trans_eq q.window.k_eq

lemma pair_estimate (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) (d : ℕ) :
    ∃ B > 0, ∀ᶠ q in (WaveBounds.regime v M S L ψ c C).l,
      let f := actual q
      let g := Carrier.mult M q.h (f * f)
      ‖osc q.n (star f) g‖ ≤ B*q.h^d ∧ ‖osc (3*q.n) f g‖ ≤ B*q.h^d := by
  have hf := demodulated hv hd hD hm H
  have hg := (hf.mul hf).source hm.1
  have ha : 0 < Passage.low v / M.ρ := div_pos (Passage.pos_low hv.a_pos) hm.1.1
  have he : ∀ᶠ q in (WaveBounds.regime v M S L ψ c C).l, Passage.low v / M.ρ ≤ q.h * q.n :=
    Eventually.of_forall (window hm.1)
  have hh := he.mono fun q hq => hq.trans (mul_le_mul_of_nonneg_left
    (show (q.n:ℝ) ≤ ((3*q.n:ℕ):ℝ) by exact_mod_cast (by omega : q.n ≤ 3*q.n)) q.band.valid.hp.le)
  obtain ⟨U,hU,h₁⟩ := estimate (N := fun q => q.n) hf.conjugate hg ha he d
  obtain ⟨V,hV,h₂⟩ := estimate (N := fun q => 3*q.n) hf hg ha hh d
  refine ⟨U+V,by positivity,?_⟩
  filter_upwards [h₁,h₂] with q hu hv'
  have hp := pow_nonneg q.band.valid.hp.le d
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right (by linarith : U ≤ U+V) hp),
    hv'.trans (mul_le_mul_of_nonneg_right (by linarith : V ≤ U+V) hp)⟩

end Corner.CubicDecay
