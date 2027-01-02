module
public import Resonant.PulseChart.Parameter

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
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}

lemma centers (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) :
    ∀ᶠ i in atTop, ∀ t ∈ timeBox (p.H i) q, ∀ r, Box r →
      ScalarModel.Center (Minimum.param B p A₀ Ξ κ i r t) := by
  filter_upwards [indexed_iff.mp hw.interior] with i hi t ht r hr
  have hc := (hi (⟨r,hr⟩,⟨r,hr⟩) t ht).self_of_nhds.center
  simpa only [pars,Function.uncurry_def,pulsePath,alongControl,FiniteMean.move_zero] using! hc

lemma fixed (ch : Charts B p A₀ Ξ γ θ q) (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ha : PulseFamily B.d D U γ ρ Y₀ p) :
    ∀ᶠ i in atTop, ∀ t ∈ timeBox (p.H i) q,
      ContinuousOn (fun r => (Ξ i r).m t) cubeSet ∧
      ContinuousOn (fun r => (finish B p A₀ Ξ κ i r).s t) cubeSet := by
  filter_upwards [inputs ch hh hf ha,centers hw,Minimum.equality hw] with i hi hj hk t ht
  apply (hi t ht).outputs (hj t ht)
  intro r hr
  simpa only [FiniteMean.move_zero] using (hk r r hr hr).self_of_nhds t ht

theorem continuous (ch : Charts B p A₀ Ξ γ θ q) (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ha : PulseFamily B.d D U γ ρ Y₀ p) :
    ∀ᶠ i in atTop, Target.DataContinuous B.d (finish B p A₀ Ξ κ i) (p.H i ^ (q+2)) := by
  have hc := fixed ch hw hf ha
  have hm := (Minimum.on_interval hw).continuous (q := q+2) (by linarith)
    ((hc.and (inside hh (by linarith : q ≤ q+1))).mono fun _ h t ht =>
      (h.1 t (h.2 t (abs_le.mpr ht))).1)
  have hs := (interval hw).continuous (q := q+2) (by linarith)
    (hc.mono fun _ hi t ht => (hi t ht).2)
  filter_upwards [inputs ch hh hf ha,hm,hs] with i hi hj hk
  have ht : (0:ℝ) ∈ timeBox (p.H i) q :=
    abs_le.mp (by rw [abs_zero]; exact Real.rpow_nonneg (hh.1 i).le _)
  have h₁ := (hi 0 ht).cube_cont
  exact ⟨h₁.1,h₁.2,hj.1,hj.2,hk.1,hk.2⟩


end Corner.PulseChart
