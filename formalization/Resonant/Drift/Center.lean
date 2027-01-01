module
public import Resonant.Drift.Mean

@[expose] public noncomputable section
namespace Corner.Drift
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
open PulsePrep FiniteMean
variable (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
  (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U) (hL : 0 < p.L)
  (hγ : 0 < γ) (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (s₀ : Charts B p A₀ Ξ γ T₀ pwr)
include q hv hl hu hL hγ hf s₀

lemma deviation :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ r, Box r →
      |deriv (Ξ i r).b 0 - speedForm B.d U (p.H i) (p.Ψ i)| ≤ C*p.H i := by
  obtain ⟨l,hs⟩ := q.start hL hγ
  obtain ⟨K,hK,hk⟩ := change hs hv B.ok hl hu q.baseline.ref
  obtain ⟨R,hR,hb⟩ := global B.ok q.baseline.ref.2.2.1
  obtain ⟨A,hA,hm⟩ := hf.2.2.1
  obtain ⟨G,hG,hg⟩ := hs.flat 1 one_pos
  have ht := center_limit hs.down
  refine ⟨2*A+8+3*R+K+2*G,by positivity,?_⟩
  filter_upwards [hk,ht.eventually hb,hm,hg,hs.mode,flat_mass hs.down 1,
    frozen_bound q B.ok hl,varies B.ok hs.down hf 2 zero_lt_two,at_zero s₀ hs.down,
    ht.eventually (Virial.regular B.ok hu.1),
    ht.eventually (Virial.regular B.ok q.baseline.ref.1)] with i hi hr' hm' hg' hm₀ h₀ hf' hh hz hU hV r hr
  have hp := hs.down.1 i
  have he := hz r hr
  have h₁ := ((hm'.2 r hr).2.2.2.2 0 (by rw [abs_zero]; positivity)).1.2.2.1
  have hψ : ClassicalField B.d ((Ξ i r).ψ 0) := h₁.1
  have hn : Pairing B.d ((Ξ i r).ψ 0) ((Ξ i r).ψ 0) = 1 := h₁.2.1
  have h₂ := mean_diff (a := 8*p.H i) (b := 0) B.ok hψ hn
    (cont_rep he.scaled) (rate_cont hV)
    (fun x hx => by rw [add_zero]; exact mul_le_mul_of_nonneg_right (hf' r hr x hx) (sq_nonneg _))
  have h₃ := Slow.mode_mean B.ok hψ hn hm₀.1.1 hm₀.1.2.1 (rate_cont hV)
    (by positivity : 0 ≤ R/p.H i) hr' (Real.rpow_pos_of_pos hp 2) (hh r hr).2.1
  rw [Real.rpow_two,show 3 * (R / p.H i) * p.H i ^ 2 = 3*R*p.H i by field_simp] at h₃
  have h₄ := (hm'.1 r hr).1.trans (mul_le_mul_of_nonneg_left h₀ hA.le)
  rw [Real.rpow_one] at h₄ hg'
  rw [original B.ok hp hU hm₀.1,he.speed]
  simp only [zero_mul,add_zero] at h₂
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₂,abs_le.mp h₃,abs_le.mp h₄,
    abs_le.mp hi,abs_le.mp hg']



theorem speed_limit (hε : 0 < ε) :
    ∀ᶠ i in atTop, SquareBound (fun r => deriv (Ξ i r).b 0 - 2*a) ε := by
  obtain ⟨C,hC,hc⟩ := deviation q hv hl hu hL hγ hf s₀
  obtain ⟨K,hK,hk⟩ := hf.2.2.2 0 1 1 one_pos
  have hh := q.built.1
  have ht (M : ℝ) : Tendsto (fun i => M*p.H i) atTop (𝓝 0) := by
    simpa using hh.2.2.const_mul M
  filter_upwards [hc,hk,Metric.tendsto_nhds.mp q.limit _ (show 0 < ε/4 by positivity),
    (ht C).eventually (gt_mem_nhds (half_pos hε)),
    (ht K).eventually (gt_mem_nhds hε)] with i hi hj ht hc' hk' r hr
  constructor
  · rw [Real.dist_eq] at ht
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (hi r hr),abs_lt.mp ht,hc']
  intro u hu'
  have hp := hh.1 i
  obtain ⟨h₁,h₂,_⟩ := hj 0 (by simp; positivity) r u hr hu'
  simp only [iteratedDeriv_one,Real.rpow_one] at h₁ h₂
  exact ⟨h₁.sub_const _,by rw [deriv_sub_const]; exact h₂.trans hk'.le⟩


end Corner.Drift
