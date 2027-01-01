module
public import Resonant.Doublet.Band

@[expose] public noncomputable section
namespace Corner.Doublet
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}

open Duo
variable {b₁ b₂ : ℝ} {u₁ u₂ : graph S.A} {X : ℂ × ℂ}
variable {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U V : ℝ → Line}


lemma threshold (hv : Calibrated v) (hm : ModelSmooth M) (S : Scale) (c A : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 32 * (A * h^2)^2 * (1+cap S c) ≤
      (h * speed v M)^2 * (period/2) := by
  have hp := mul_pos (sq_pos_of_pos (pos_speed hv hm)) (half_pos Meridian.positive)
  have ht : Tendsto (fun h : ℝ => 32*A^2*(1+cap S c)*h^2) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hh.pow 2).const_mul (32*A^2*(1+cap S c))
  filter_upwards [ht.eventually (ge_mem_nhds hp)] with h he
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg h)]

lemma BandAt.estimate (H : BandAt v M S L c C h) (hn : NearEnergy v M L c h n 0)
    (hf : CMode v M h 0 (L h n 0 σ) f) (hw : Independent u w (period/2))
    (hu : Residual M h (operator S M h 0) (waveCompare v M h n 0) ε u)
    (hv : Residual M h (operator S M h 0) (waveCompare v M h n 0) ε w)
    (he : 32 * ε^2 * (1+cap S c) ≤ (h * speed v M)^2 * (period/2)) (hε : 0 ≤ ε) :
    ∃ X, ‖X‖ ≤ 4 ∧ h * speed v M * Real.sqrt
      (Rungs.weight M h (mix u w X - Meridian.lift S hf.1)) ≤ 32 * (1+cap S c) * ε := by
  let B := H.valid.bound S
  have hy : (B.problem 0).Eigen (L h n 0 σ) (Meridian.lift S hf.1) :=
    (((B.data H.scale 0).classical hf.1).mp hf).2
  have hs : Rayleigh.mass (Meridian.lift S hf.1) ≤ 2*(period/2) := by
    rw [Rayleigh.mass,J_lift,(read (Meridian.mem hf.1)).normal_iff.mp hf.2.1,
      Real.sq_sqrt Meridian.positive.le]
    exact le_of_eq (by ring)
  obtain ⟨R⟩ := resolve (B.problem 0)
  obtain ⟨X,hX,_,hg⟩ := (H.cluster hn R).approx hy (H.inside hn σ) hs (half_pos Meridian.positive)
    hw hu hv he hε
  exact ⟨X,hX,hg⟩

def Near (M : Cylinder) (S : Scale) (h d : ℝ) (hf : rapidWave f)
    (hg : rapidWave g) :=
  ∃ X, ‖X‖ ≤ 4 ∧ Real.sqrt (Rungs.weight M h
    (mix (Meridian.lift S hg) (Meridian.lift S (star_rapid hg)) X - Meridian.lift S hf)) ≤ d*h



theorem proximity (hv : Calibrated v) (hm : ModelSmooth M) (hc : Envelope.Corrections v M U V)
    (hs : Envelope.Symbolic 2 (Envelope.first M)) (he : ∀ i j, Shear.Expansion S M i j)
    (L : Levels) (c C : ℝ) (hp : 0 < c) :
    ∃ d > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ H : BandAt v M S L c C h,
      ∀ n, ∀ hn : NearEnergy v M L c h n 0, ∀ σ f, ∀ hf : CMode v M h 0 (L h n 0 σ) f,
        Near M S h d hf.1 (Ripple.wave_ok hv hm hc (H.point hn)) := by
  obtain ⟨A,hA,ha⟩ := Ripple.trial hv hm hc hs he
  have hg := Ripple.gram hv hm hc S
  rw [Ripple.limit,eventually_comap] at ha hg
  let B := Flux.errorFactor M * A
  have hB : 0 < B := mul_pos (Flux.factor_pos hm) hA
  have h₁ := pos_speed hv hm
  have h₂ : 0 < cap S c := by unfold cap; positivity
  refine ⟨32 * (1+cap S c) * B / speed v M,by positivity,?_⟩
  filter_upwards [ha,hg,threshold hv hm S c B] with h ht hu hk H n hn σ f hf
  let q := H.point hn
  have hz := ht q rfl
  have hr := hz.residual hv H.scale hm H.valid q.t.2
  have hr' := hz.conjugate.residual hv H.scale hm H.valid q.t.2
  have hrw : Rungs.family S M q.h q.t 0 = operator S M h 0 := Rungs.endpoint _ _ _ _
  simp only [hrw,show q.center = _ from H.center hn,← mul_assoc] at hr hr'
  obtain ⟨X,hX,hj⟩ := H.estimate hn hf (hu q rfl) hr hr' hk (mul_nonneg hB.le (sq_nonneg _))
  refine ⟨X,hX,?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos H.valid.hp h₁)
  refine hj.trans_eq ?_
  change 32 * (1+cap S c) * (B*h^2) = _
  field_simp


end Corner.Doublet
