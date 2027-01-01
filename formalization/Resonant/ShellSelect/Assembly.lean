module
public import Resonant.ShellSelect.Cover

@[expose] public noncomputable section
namespace Corner.ShellSelect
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
variable {I : ℕ → ℕ} {m₀ : ℕ} {b₀' : ℝ}
open PulseChart ShellUpper

theorem assemble (s : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hne : D.Nonempty)
    (hu : Reference v B.d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hρ : ρ < B.d.r₀) (hcube : ∀ {m : ℕ}, 2 ≤ m → ∀ᶠ b in atTop, Uniform B.d p m b)
    (hi : StrictMono I) (hH : p.H = H ∘ I) (he : p.L = L)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (hz : FrozenMatch v p B.d D A₀)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    Chosen v B.d D U H L ρ Y₀ := by
  have hh := s.built.1
  have hs := Separation.paths (B := B) hh ch.1 ch.2
  obtain ⟨κ,⟨hκ,hc⟩,hr⟩ :=
    (((PulseChart.rooms ch hh).and hs.controls_at).and (PulseRoot.uniform ch hh)).exists
  obtain ⟨θ,⟨_,hθ⟩,_⟩ := (hκ.and (eventually_gt_atTop 0)).exists
  obtain ⟨β,hβ,hq⟩ := hθ.exists
  obtain ⟨q,_,hw⟩ := hq.exists
  let m := max θ (κ*4) + 1
  have htm : θ < m := (le_max_left ..).trans_lt (lt_add_one _)
  have hkm : κ*4 < m := (le_max_right ..).trans_lt (lt_add_one _)
  obtain ⟨M,hM⟩ := exists_nat_gt (max m 2)
  have hm : 2 ≤ M := by exact_mod_cast ((le_max_right ..).trans_lt hM).le
  have h₁ := (le_max_left ..).trans_lt hM
  obtain ⟨b,⟨hb,hb'⟩,hcore⟩ := (((PulseCover.window ch hc hw hl hz hm h₁ htm hkm).and
    (eventually_gt_atTop 0)).and (hcube hm)).exists
  exact from_coverage s hv hl hne hu hL hγ hρ hcore hi hH he hf hz ch hβ
    (hq.mono fun _ h => h.2) hm hb' hr hb

end Corner.ShellSelect
