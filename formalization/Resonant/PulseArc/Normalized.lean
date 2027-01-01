module
public import Resonant.PulseArc.Curve

@[expose] public noncomputable section
namespace Corner.PulseArc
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
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}
open Turning
variable {g₁ y₁ c₁ f₁ h₁ : ℕ → Controls → Line} {η ξ δ : ℝ}

abbrev inv (B : Base N) (p : Pulses N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (κ : ℝ) (i : ℕ) (r : Controls) (t : ℝ) :=
  ((PulseChart.finish B p A₀ Ξ κ i r).s t)⁻¹

lemma inv_regular (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) :
    Control.Interval hh q (inv B p A₀ Ξ κ) := by
  have hd : ContDiffAt ℝ ω (fun z : ScalarModel.Param (X B) => (ScalarModel.scale z)⁻¹) 0 :=
    ScalarModel.scale_reg.inv (by rw [ScalarModel.scale_one]; exact one_ne_zero)
  exact fun n => (hw.params κ n).map hd hw.origin

lemma scale_limit (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) :
    approaches hh (fun i r => (PulseChart.finish B p A₀ Ξ κ i r).s 0) 1 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply indexed_iff.mpr
  filter_upwards [indexed_iff.mp (hw.unit (half_pos hε))] with i hi j
  have ht : (0:ℝ) ∈ times (indexed hh ControlLine) q (i,j) :=
    abs_le.mp (by rw [abs_zero]; exact Real.rpow_nonneg (hh.1 i).le _)
  simpa only [Real.dist_eq,Control.point,Directional.chart,Function.uncurry_def,pulsePath,
    alongControl,FiniteMean.move_zero] using! (hi j _ ht).trans_lt (half_lt_self hε)

lemma restrict (hf : Control.Interval hh q f₁) (hs : q ≤ Q) :
    Control.Interval hh Q f₁ := by
  let R := indexed hh ControlLine
  have ht : ∀ᶠ i in R.l, MapsTo id (times R Q i) (times R q i) := by
    apply indexed_iff.mpr
    filter_upwards [inside hh hs] with i hi j t ht
    exact hi t (abs_le.mpr ht)
  exact fun n => (hf n).pull (times_compact R Q) continuous_id ht

lemma normalized (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh)
    (hc : Curve hh (fun i r => (Ξ i r).m) (q+1) a) :
    Curve hh (fun i r => (PulseChart.finish B p A₀ Ξ κ i r).normalized) (q+1) a := by
  have ht := scale_limit hw
  unfold approaches at ht
  have hi : approaches hh (fun i r => inv B p A₀ Ξ κ i r 0) 1 := by
    simpa only [inv_one] using! ht.inv₀ one_ne_zero
  have hs := hc.product (restrict (inv_regular hw) (by linarith)) hi
  simpa only [ScalarChart.normalized,div_eq_mul_inv] using! hs

structure DataOn (hh : Down H) (Ξ : ℕ → Controls → ScalarChart N) (q a : ℝ) : Prop where
  pos : 0 < a
  speed : approaches hh (fun i r => deriv (Ξ i r).b 0) (2*a)
  raw : Curve hh (fun i r => (Ξ i r).m) q a
  rescaled : Curve hh (fun i r => (Ξ i r).normalized) q a

theorem data (s : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) (ch : Charts B p A₀ Ξ γ θ q)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
    (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β s.built.1) :
    DataOn s.built.1 (PulseChart.finish B p A₀ Ξ κ) (q+1) a := by
  have h₀ := Minimum.estimates s hv hl hu hL hγ ch hf (Minimum.core_origin hw)
    (Minimum.match_at_zero hw)
  have hb : Vanishing (fun i r => deriv (Ξ i r).b 0 - 2*a) :=
    fun _ hε => (Corner.Drift.speed_limit s hv hl hu hL hγ hf ch hε).mono
      fun _ hi => Bound.real.mpr hi
  have hc := curve h₀ hb (Minimum.on_interval hw)
  exact ⟨s.positive,approaches.of_error hb s.built.1,hc,normalized hw hc⟩


end Corner.PulseArc
