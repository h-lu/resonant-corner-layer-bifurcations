module
public import Resonant.SupWave.Tail

@[expose] public noncomputable section
namespace Corner.SupWave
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
open Orbit
variable {q : Point v M S L ψ c C}


lemma truncate (ha : A 0 = fun _ => Ripple.ground v) (q : Point v M S L ψ c C) (j : ℕ) :
    trunc A (j+1) q = LeadingWave v (Compass.angles v M q.h q.n 0) +
      ∑ l ∈ Finset.range j, q.h^(l+1) • coefficient v M A (l+1) q.momentum := by
  rw [trunc,Triangular.eval,Finset.sum_range_succ',pow_zero,one_smul,add_comm,
    Point.momentum,WaveBounds.leading ha M q.h q.n 0]
  apply congrArg (LeadingWave v (Compass.angles v M q.h q.n 0) + ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  funext z x
  simp [Complex.real_smul]

lemma restore (hv : Calibrated v) (q : Point v M S L ψ c C) (hb : 0 < b) (n : ℕ) :
    b*q.h^n ≤ b*(1+Passage.high v)^n * (q.h/q.momentum)^n := by
  have hk : 0 < q.momentum := q.window.lower hv
  have hm : q.momentum ≤ 1+Passage.high v :=
    q.window.band.2.trans (le_add_of_nonneg_left zero_le_one)
  rw [mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.band.valid.hp.le ?_ n) hb.le
  rw [← mul_div_assoc,le_div_iff₀ hk,mul_comm]
  exact mul_le_mul_of_nonneg_right hm q.band.valid.hp.le

lemma pointwise (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) (i j n : ℕ) :
    ∃ B > 0, ∀ᶠ q in (regime v M S L ψ c C).l,
      WaveError (actual q - trunc A n q) i j (B*(q.h/q.momentum)^n) := by
  obtain ⟨K,hk,he⟩ := sobolev i j
  obtain ⟨B,hB,ht⟩ := below hv hd hD hm H hk n
  refine ⟨B*(1+Passage.high v)^n,by unfold Passage.high; positivity,?_⟩
  filter_upwards [ht] with q hq z x
  exact (he (sub_rapid (demod_rapid q.frame.1 q.n) (trunc_rapid H n q)) z x).trans
    (hq.trans (restore hv q hB n))

theorem expansion (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) :
    WaveExpansion v M L ψ (Compass.angles v M) c := by
  refine ⟨coefficient v M A,fun l k hk => ⟨coefficient_rapid H.beta (H.amplitude l) k,
    coefficient_regular hm.1 H.beta (H.amplitude l) hk⟩,?_⟩
  intro i j J
  obtain ⟨B,hB,ht⟩ := pointwise hv hd hD hm H i j (J+1)
  let P (h : ℝ) (n : ℕ) := WaveError (demodulate n (ψ h n 0) -
    (LeadingWave v (Compass.angles v M h n 0) +
      ∑ l ∈ Finset.range J, h^(l+1) • coefficient v M A (l+1) (meridianK M h n))) i j
      (B*(h/meridianK M h n)^(J+1))
  have hu : ∀ᶠ q in (regime v M S L ψ c C).l, P q.h q.n := by
    filter_upwards [ht] with q hq
    rw [truncate H.ground] at hq
    exact hq
  refine ⟨B,hB,?_⟩
  filter_upwards [WaveBounds.uniform H.ready hu] with h hh n m hn _
  have h₀ := hn.1.resolve_left (by simp [hm.2.1])
  subst m
  exact hh n hn

theorem waves (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (hl : Enumerates v M L) :
    ∃ ψ, Waves v M L ψ := by
  obtain ⟨S,ψ,c,C,A,H⟩ := WaveGram.plane hv hd hD hm hl
  exact ⟨ψ,H.complete hm.2.1 hl (expansion hv hd hD hm H)⟩


end Corner.SupWave
