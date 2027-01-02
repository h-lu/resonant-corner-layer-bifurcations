module
public import Resonant.Tail.Package
public import Resonant.Separation.Assembly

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

/-- The scale parameter is fixed first, then the amplitude, disk and time
powers. In particular the completion can be kept fixed as time shrinks. -/
lemma rooms (ch : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H) :
    ∀ᶠ κ in atTop, ∀ᶠ θ in atTop, T₀ < θ ∧
      ∀ᶠ β in atTop, 0 < β ∧ ∀ᶠ q in atTop,
        pwr < q ∧ Minimum.Fits B p A₀ Ξ γ κ θ q β hh := by
  have s := Separation.paths (B := B) hh ch.1 ch.2
  filter_upwards [s.controls_at,s.decays] with κ hc hk
  filter_upwards [s.recognized hc,eventually_gt_atTop T₀,eventually_gt_atTop (5*κ)] with θ hr hθ hw
  refine ⟨hθ,?_⟩
  filter_upwards [hc.disks θ p.L,eventually_gt_atTop 0,eventually_gt_atTop (γ+5*κ)] with β hd hβ hb
  refine ⟨hβ,?_⟩
  filter_upwards [eventually_gt_atTop pwr,hr,hk,hd] with q hp h₁ h₂ h₃
  exact ⟨hp,enclose (shorten s.toPaths hp.le) hθ.le hw hb h₁ h₂ h₃⟩

lemma real (ch : Charts B p A₀ Ξ γ T₀ pwr) (hq : pwr ≤ q)
    (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) : Charts B p A₀ Ξ γ θ q := by
  refine ⟨hw.power,indexed_iff.mp hw.rect,fun k => ?_,fun K hK => ?_⟩
  · obtain ⟨C,hC,hb⟩ := hw.bounds k
    exact ⟨C,hC,indexed_iff.mp hb⟩
  obtain ⟨C,hC,hb⟩ := ch.2.2.2 K hK
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,Control.inside hh hq] with i hi hj j
  exact ⟨(hi j).1,fun t ht => (hi j).2 _ (hj t (abs_le.mpr ht))⟩

def finish (B : Base N) (p : Pulses N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (κ : ℝ) (i : ℕ) (r : Controls) :=
  completeChart B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r).toRealChart
    (p.H i) (p.H i^κ)

def level (B : Base N) (p : Pulses N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (κ : ℝ) (i : ℕ) (r : Controls) :=
  completeLevel B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r).toRealChart
    (p.H i) (p.H i^κ)

lemma spectrum (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) :
    SpectralPaths p.H p.L θ q β (pulsePath p B.d A₀ Ξ)
      (fun i j t => finish B p A₀ Ξ κ i (alongControl j t))
      (fun i j t => level B p A₀ Ξ κ i (alongControl j t)) := by
  refine ⟨?_,fun _ he => indexed_iff.mp (hw.unit he),fun k => ?_,fun k l => ?_⟩
  · filter_upwards [indexed_iff.mp hw.spectrum] with i hi j
    exact (hi j).mono fun _ ha => ⟨rfl,ha⟩
  · obtain ⟨C,hc,hb⟩ := (hw.scale k).out
    exact ⟨C,hc,indexed_iff.mp hb⟩
  obtain ⟨C,hc,hb⟩ := (hw.hol k l).out
  exact ⟨C,hc,indexed_iff.mp hb⟩


end Corner.PulseChart
