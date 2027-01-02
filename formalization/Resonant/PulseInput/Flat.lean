module
public import Resonant.PulseInput.Residual
public import Resonant.Minimum.Scale

@[expose] public noncomputable section
namespace Corner.PulseInput
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)

def mainTerm (B : Base N) (p : Pulses N) (i : ℕ) (r : Controls) :=
  p.nu i • Slope.trial B p i r

include q₀
lemma pulse_size (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ) :
    Control.Rapid p.H (mainTerm B p) := by
  obtain ⟨b,hb⟩ := Minimum.trial_poly q₀.toStage hv q₀.label hu q₀.exponent hγ
  intro K
  unfold mainTerm
  simpa only [sub_add_cancel] using
    hb.smul (Minimum.nu_small q₀.built.1 (K-b)) q₀.built.1

lemma decompose (hs : Band B V (p.H i)) (j : ControlLine) {t : ℝ}
    (ht : (t,(0:ℝ)) ∈ region (p.H i)) (hc : Smooth B.d.closed
      (PulsePrep.err p B.d A₀ i 0 (timeH (p.H i) t) j.1.val)) :
    physicalErr B p A₀ i j (t,0) =
      Directional.restrict B (PulsePrep.err p B.d A₀ i 0 (timeH (p.H i) t) j.1.val) +
      (timeH (p.H i) t / p.H i) • mainTerm B p i j.1.val := by
  obtain ⟨_,_,hb⟩ := q₀.built.2.2
  obtain ⟨he,hf⟩ := hb.reg i
  have hr₁ : ContinuousOn (Fast.source p i) B.d.closed :=
    (continuous_const.mul (Annulus.lap_reg he.1).continuous).continuousOn
  have hr₂ : ContinuousOn (slowSource p i) B.d.closed :=
    (continuous_const.mul (Annulus.lap_reg hf.1).continuous).continuousOn
  have hr₀ : ContinuousOn (PulsePrep.err p B.d A₀ i 0 (timeH (p.H i) t) j.1.val) B.d.closed :=
    fun _ hx => (hc _ hx).continuousAt.continuousWithinAt
  ext x
  have hm := q₀.split (Ioo_subset_Icc_self ht) j.1.2 j.2.2 0 x.property 0
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,move_zero] at hm
  rw [← (err_lift q₀ hs j _ ht).1 x]
  simp only [resAt,alongControl,move_zero,mainTerm,Slope.trial,Fast.drive,Slope.slow,
    ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,smul_eq_mul]
  rw [← restrict_real (B := B) hr₀ x,← restrict_real (B := B) hr₁ x,
    ← restrict_real (B := B) hr₂ x,hm,← Slope.ratio q₀.built.1 i]
  simp only [Fast.source,PulsePrep.fast,slowSource,Pi.smul_apply,smul_eq_mul]
  ring



omit q₀ in
lemma rapid_cost {G : ℕ → Controls → X B}
    (hg : Control.Rapid p.H G) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
    (π₀ : ι → ControlLine) :
    Cost R true (fun i => G (I i) (π₀ i).1.val) := by
  change ∀ K : ℝ, ∀ᶠ i in R.l, ‖G (I i) (π₀ i).1.val‖ ≤ R.h i ^ K
  intro K
  obtain ⟨C,hC,hb⟩ := hg (K+1)
  have ht : Tendsto (fun i => C * R.h i) R.l (𝓝 0) := by simpa using R.zero.const_mul C
  filter_upwards [R.pos,hI.eventually hb,ht.eventually (gt_mem_nhds zero_lt_one)]
    with i hi he hc
  have hn := (he _ (π₀ i).1.2).1
  rw [← hH,Real.rpow_add_one hi.ne',mul_comm _ (R.h i),← mul_assoc] at hn
  exact hn.trans (mul_le_of_le_one_left (by positivity) (le_of_lt hc))

variable (hv : Calibrated v) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
  (ht : Tendsto σ R.l (𝓝 0)) (π₀ : ι → ControlLine)
include hv hI hH ht
omit hv in
lemma rest_flat :
    Cost R true (fun i => Directional.restrict B (PulsePrep.err p B.d A₀ (I i) 0
      (timeH (p.H (I i)) (σ i)) (π₀ i).1.val)) := by
  obtain ⟨C,hC,hc⟩ := q₀.err_jet B.ok 0 0
  have hz : Rate R true (fun i => (p.H (I i))^(3*(p.J+I i))) := by
    change ∀ K : ℝ, ∀ᶠ i in R.l, (p.H (I i))^(3*(p.J+I i)) ≤ R.h i ^ K
    intro K
    filter_upwards [hI.eventually (PulsePrep.flat_mass q₀.built.1 K)] with i hi
    rwa [hH]
  have hp := q₀.built.1.1
  apply Cost.of_le ((Rate.const R hC.le).prod hz (.of_forall fun i => pow_nonneg (hp _).le _))
  filter_upwards [hI.eventually hc,eventual_band q₀.baseline.ref.1 hH ht] with i hi he
  exact (Slope.jet_control (B := B) (mul_nonneg hC.le (pow_nonneg (hp _).le _))
    (hi _ (Ioo_subset_Icc_self he.2)) _ (π₀ i).1.2).1

theorem error_flat (hu : Reference v B.d D U) (hγ : 0 < γ) :
    Cost R true (fun i => physicalErr B p A₀ (I i) (π₀ i) (σ i,0)) := by
  have hm := rapid_cost (pulse_size q₀ hv hu hγ) hI hH π₀
  have hw := constant_bound ht.rexp
  obtain ⟨_,_,hc⟩ := q₀.err_jet B.ok 0 0
  apply ((rest_flat q₀ hI hH ht π₀).add (hm.smul hw)).congr
  filter_upwards [hI.eventually hc,eventual_band q₀.baseline.ref.1 hH ht] with i hi he
  rw [decompose q₀ he.1 _ he.2 (hi _ (Ioo_subset_Icc_self he.2) _ (π₀ i).1.2).1]
  rw [timeH,mul_div_cancel_left₀ _ (q₀.built.1.1 _).ne']


end Corner.PulseInput
