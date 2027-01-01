module
public import Resonant.Slow.Paired

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}

open PulsePrep
variable {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N}

theorem second_pair (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ) :
    SeqFlat p.H (PulsePrep.slow p d) := by
  obtain ⟨_,hs⟩ := q.start hL hγ
  obtain ⟨M,_,hf⟩ := q.trials
  obtain ⟨hc,ht,_⟩ := q.tests.1 p.χ₂ (by simp)
  unfold PulsePrep.slow
  simp only [hf]
  exact flat_test hv hd hl hu hs M hc ht

theorem slow_response (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p d D U A₀ γ p₀ Ξ) (b : ℝ) :
    ∀ᶠ i in atTop, SquareBound (test p d Ξ p.f i) ((p.H i)^b) := by
  obtain ⟨C,hC,he⟩ := second_pair q hv hd hl hu hL hγ (|b|+1) (by positivity)
  have ht : Tendsto (fun i => (1+C)*p.H i) atTop (𝓝 0) := by
    simpa using q.built.1.2.2.const_mul (1+C)
  filter_upwards [q.transfer hv hd hl hu hL hγ hf (|b|+1) (by positivity),he,
    ht.eventually (gt_mem_nhds zero_lt_one),q.built.1.2.2.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hc ht' hh
  have hp := q.built.1.1 i
  have ha : (p.H i)^(|b|+1) + C*(p.H i)^(|b|+1) ≤ (p.H i)^b := by
    rw [← one_add_mul,Real.rpow_add_one hp.ne',mul_comm _ (p.H i),← mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (le_of_lt ht')).trans
      (Real.rpow_le_rpow_of_exponent_ge hp (le_of_lt hh) (le_abs_self _))
  have hb := recenter (hi (p.f i) (by simp)) (b := 0) (by rw [sub_zero]; exact hc) ha
  simp only [sub_zero] at hb
  exact hb

theorem forcing_response (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p d D U A₀ γ p₀ Ξ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, SquareBound
      (fun r => PulsePrep.projected p d A₀ Ξ i r / p.S i - d₀*(r i).1) ε :=
  q.projected_response hv hd hl hu hL hγ hf (second_pair q hv hd hl hu hL hγ) hε


end Corner.Slow
