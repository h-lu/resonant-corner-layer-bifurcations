module
public import Resonant.PulseChart.Bounds

@[expose] public noncomputable section
namespace Corner.PulseChart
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
variable {κ β θ q P Q : ℝ} {hh : Down p.H}
open Corner.Separation

lemma freeze (hh : Down p.H) (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (hq : p₀ ≤ q) (κ : ℝ) :
    Freeze v p B.d D U A₀ γ q (finish B p A₀ Ξ κ) := by
  obtain ⟨he,hr,⟨C,hC,hf⟩,hv⟩ := hf
  refine ⟨he,hr,⟨C,hC,?_⟩,?_⟩
  · filter_upwards [hf,inside hh hq] with i hi ht
    refine ⟨hi.1,fun r h => ?_⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hi.2 r h
    exact ⟨h₁,h₂,h₃,h₄,fun t ha => h₅ t (abs_le.mpr (ht t ha))⟩
  intro k l K hK
  obtain ⟨C,hC,hb⟩ := hv k l K hK
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi he t ht
  exact hi t (ht.trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (hh.1 i) (le_of_lt he) hq) (by split <;> norm_num)))

variable {I : ℕ → ℕ} {m₀ : ℕ} {b₀' : ℝ}

theorem reduction (s : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hne : D.Nonempty)
    (hu : Reference v B.d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hi : StrictMono I) (hH : p.H = H ∘ I) (he : p.L = L)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (hz : FrozenMatch v p B.d D A₀)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (hb : 0 < β)
    (hw : ∀ᶠ q in atTop, Minimum.Fits B p A₀ Ξ γ κ θ q β s.built.1)
    (hc : ∀ᶠ i in atTop, Target.DataContinuous B.d (finish B p A₀ Ξ κ i) (p.H i ^ P))
    (hm : 2 ≤ m₀) (hB : 0 < b₀') (ht : 0 < θ) (htm : θ < m₀)
    (hs : ∀ᶠ q in atTop, Tail.Scalars p B.d D A₀ (finish B p A₀ Ξ κ) b₀' m₀ γ θ q) :
    PulseReduction v B.d D U H L γ ρ Y₀ := by
  obtain ⟨q,⟨⟨hq,h₁⟩,h₂⟩⟩ :=
    ((hw.and (eventually_ge_atTop p₀)).and (eventually_ge_atTop pwr)).exists
  have hf' := freeze s.built.1 hf h₁ κ
  have hr := real ch h₂ hq
  refine Tail.package s B.2 hi hH he hq.power hf' hz (scale hq) (Minimum.on_interval hq)
    (inverse ch s.built.1) hc hm hB ht htm
    (Minimum.responses s hv hl hne hu hL hγ hr hf' hq) hs ?_
  filter_upwards [hw,eventually_ge_atTop pwr] with Q hQ ha
  exact ⟨(real ch ha hQ).2,graphs hQ hb⟩


end Corner.PulseChart
