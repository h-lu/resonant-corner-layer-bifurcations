module
public import Resonant.PulseSheet.Canonical

@[expose] public noncomputable section
namespace Corner.PulseSheet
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

def choose (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (κ : ℝ) (i : ℕ) (r : Controls) :=
  canonical B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r) (p.H i) (p.H i ^ κ)

lemma fits (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) :
    Minimum.Fits B p A₀ (choose B p A₀ Ξ κ) γ κ θ q β hh := by
  refine ⟨⟨hw.power,?_,hw.bounds⟩,hw.width,hw.disk,hw.origin,hw.interior,hw.center,hw.fixed⟩
  obtain ⟨c,hc,hu⟩ := Quadratic.uniqueness (𝕜 := ℝ) (A := X B)
  filter_upwards [hw.rect,hw.ready hc hu] with z hz hr
  filter_upwards [hz,hr] with a ha he
  refine ⟨ha.1,ha.2.1,ha.2.2.1,fun t ht => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := ha.2.2.2 t ht
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,minimum (σ := Ξ z.1 (alongControl z.2 a)) (he t ht)⟩

lemma charts (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (hp : pwr ≤ q) :
    Charts B p A₀ (choose B p A₀ Ξ κ) γ θ q := by
  have hv := PulseChart.real ch hp hw
  exact ⟨hv.1,indexed_iff.mp (fits hw).rect,hv.2.2⟩

lemma frozen (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (κ : ℝ) :
    Freeze v p B.d D U A₀ γ p₀ (choose B p A₀ Ξ κ) := hf

def Coverage (B : Base N) (p : Pulses N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (κ : ℝ) (D : Set (E N)) (b : ℝ) (m : ℕ) (q : ℝ) :=
  ∀ᶠ i in atTop, ∀ r, Box r →
    Turning.Slices (p.dataAt B.d r) D b m 0 (p.H i) q (choose B p A₀ Ξ κ i r)

variable {m₁ : ℕ}
lemma physical_on (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh)
    (hq : q < Q) (he : Coverage B p A₀ Ξ κ D b m₁ Q) :
    PulseArc.PhysicalOn p B.d D A₀ (choose B p A₀ Ξ κ) b m₁ Q := by
  obtain ⟨c,hc,hu⟩ := Quadratic.uniqueness (𝕜 := ℝ) (A := X B)
  filter_upwards [he,PulseRoot.ready hw hc hu,hh.2.2.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hj hk r hr
  have hs := hj r hr
  have hz : (0:ℝ) ∈ timeBox (p.H i) q := abs_le.mp
    (abs_zero.le.trans (Real.rpow_nonneg (hh.1 i).le q))
  let A := Directional.alter B (hs _ hz).slice.mean
  exact physical (A := A) (B := B) (σ := Ξ i r) hs (hh.1 i)
    (Real.rpow_lt_rpow_of_exponent_gt (hh.1 i) hk hq) (hi r hr)


end Corner.PulseSheet
