module
public import Resonant.PulseCover.Transfer

@[expose] public noncomputable section
namespace Corner.PulseCover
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
open Corner.Inner Prescription
variable {m₁ : ℕ} {m₂ m₃ : ℝ} {R₀ : Refs N}

abbrev ControlledAt (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (hh : Down p.H) (κ : ℝ) :=
  ControlAt B (indexed hh ControlLine) (Function.uncurry (pulsePath p B.d A₀ Ξ)) κ

lemma small (ch : Charts B p A₀ Ξ γ T₀ pwr) (h : ControlledAt B p A₀ Ξ hh κ) (u : ℝ) :
    ∀ᶠ Q in atTop, ∀ᶠ i in atTop, ∀ r, Box r → ∀ t ∈ timeBox (p.H i) Q,
      Bound B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r).toRealChart
        (p.H i) (p.H i ^ κ) u t := by
  filter_upwards [root (Separation.paths (B := B) hh ch.1 ch.2) h u] with Q hQ
  filter_upwards [indexed_iff.mp hQ] with i hi r hr t ht
  have he := hi (⟨r,hr⟩,⟨r,hr⟩) _ ht
  simpa only [Function.uncurry_def,pulsePath,alongControl,FiniteMean.move_zero] using! he

lemma window (ch : Charts B p A₀ Ξ γ T₀ pwr) (h : ControlledAt B p A₀ Ξ hh κ)
    (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh)
    (hl : Label B.d D) (hz : FrozenMatch v p B.d D A₀)
    (hm : 2 ≤ m₁) (hr : m₂ < m₁) (ht : θ < m₂) (hk : κ*4 < m₂) :
    ∀ᶠ b in atTop, ∀ᶠ Q in atTop, PulseSheet.Coverage B p A₀ Ξ κ D b m₁ Q := by
  obtain ⟨c,hc,hu⟩ := Quadratic.uniqueness (𝕜 := ℝ) (A := X B)
  filter_upwards [recovery hh hl hz hm hr (lt_add_one (m₁:ℝ))] with b hb
  filter_upwards [short_iff.mp hb,small ch h (m₁+1),eventually_gt_atTop q] with Q hQ h₁ h₂
  filter_upwards [hQ,h₁,hh.2.2.eventually (gt_mem_nhds zero_lt_one),PulseRoot.ready hw hc hu,
    radius (centers hh) B hc ht hk] with i hi hb' h₃ ha hR r hr' t ht'
  have h₄ := ht'.trans_lt (Real.rpow_lt_rpow_of_exponent_gt (hh.1 i) h₃ h₂)
  exact covers (σ := Ξ i r) (ha r hr') h₄ hR (hi t ht' r hr')
    (tiny (ha r hr' t (abs_le.mp h₄.le)) (hb' r hr' t (abs_le.mp ht')))


end Corner.PulseCover
