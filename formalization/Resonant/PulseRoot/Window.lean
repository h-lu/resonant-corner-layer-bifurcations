module
public import Resonant.PulseRoot.Distance

@[expose] public noncomputable section
namespace Corner.PulseRoot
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

abbrev ReadyAt (B : Base N) (p : Pulses N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) (θ κ β c t : ℝ) :=
  Ready B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r).toRealChart
    (p.H i) p.L θ (p.H i^κ) β c t

lemma ready (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) (hc : 0 < c) (hu : Uniqueness B c) :
    ∀ᶠ i in atTop, ∀ r, Box r → ∀ t ∈ timeBox (p.H i) q, ReadyAt B p A₀ Ξ i r θ κ β c t := by
  filter_upwards [indexed_iff.mp (hw.ready hc hu)] with i hi r hr t ht
  have he := (hi (⟨r,hr⟩,⟨r,hr⟩)).self_of_nhds _ ht
  simpa only [Function.uncurry_def,pulsePath,alongControl,FiniteMean.move_zero] using! he

def Uniform (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (κ q : ℝ) :=
  ∀ᶠ i in atTop, ∀ r, Box r → ∀ t ∈ timeBox (p.H i) q,
    Accurate B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r).toRealChart
      (p.H i) (p.H i^κ) t (p.H i)

lemma uniform (ch : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H) :
    ∀ᶠ κ in atTop, ∀ᶠ q in atTop, Uniform B p A₀ Ξ κ q := by
  filter_upwards [accuracy (Separation.paths (B := B) hh ch.1 ch.2) 1] with κ hk
  filter_upwards [hk] with q hq
  filter_upwards [indexed_iff.mp hq] with i hi r hr t ht
  have he := hi (⟨r,hr⟩,⟨r,hr⟩) _ ht
  simpa only [Function.uncurry_def,pulsePath,alongControl,FiniteMean.move_zero,
    Real.rpow_one] using! he

theorem roots (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh)
    (hu : Uniform B p A₀ Ξ κ q) :
    PulseArc.Roots p B.d (PulseChart.finish B p A₀ Ξ κ) q := by
  obtain ⟨c,hc,hv⟩ := Quadratic.uniqueness (𝕜 := ℝ) (A := X B)
  intro ε he
  filter_upwards [ready hw hc hv,hu,hh.2.2.eventually (Iic_mem_nhds he)]
    with i hi hj hk r hr t ht
  have h₀ := (hi _ hr 0 (abs_le.mp
    ((abs_zero.le).trans (Real.rpow_nonneg (hh.1 i).le q)))).slice
  exact Turning.increase (hh.1 i) h₀.frame.2.2.2.2
    (estimates (hi _ hr t (abs_le.mp ht)) (hj _ hr t (abs_le.mp ht)) h₀) hk


end Corner.PulseRoot
