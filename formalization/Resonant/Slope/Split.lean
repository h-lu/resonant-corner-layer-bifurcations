module
public import Resonant.Slope.Error

@[expose] public noncomputable section
namespace Corner.Slope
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
open Zoom
variable {δ : ℝ}
variable (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
  (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
  (hL : 0 < p.L) (hγ : 0 < γ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
  (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
include q hv hl hu hL hγ ch

def source (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (r : Controls) :=
  errD B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (p.H i)

def normalized (B : Base N) (p : Pulses N) (A₀ : Past N) (j i : ℕ) (r : Controls) :=
  (p.nu i)⁻¹ • iteratedDeriv j (source B p A₀ i r) 0

omit q hv hl hu hL hγ ch in
lemma evaluate (hs : JointAt B (fun t => residual d U (timeH h t)) 0)
    (j : ℕ) (x : B.d.closed) :
    iteratedDeriv j (errD B d U h) 0 x = logD j (fun t => residual d U t x) h := by
  have he : (fun t => residual d U (timeH h t) x) =ᶠ[𝓝 (0:ℝ)]
      (fun t => errD B d U h t x) := hs.represent.mono fun _ ht => ht x
  exact ((he.iteratedDeriv_eq j).trans
    (LogBounds.post_linear (ContinuousMap.evalCLM ℝ x) hs.smooth j)).symm

lemma split (j : ℕ) :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
      let w := move r u t
      normalized B p A₀ j i w = rest B p A₀ j i w + trial B p i w := by
  have hh := q.built.1
  obtain ⟨_,_,hb⟩ := q.err_jet B.ok 0 j
  have hp := Fast.tame q hv hl hu hL hγ
  filter_upwards [Drift.open_slices ch hh,hb,hp.1.1,hp.2.1] with i hi hj he hf r u hr hw
  obtain ⟨_,hv',_⟩ := (hj _ (PulsePrep.middle hh i) r hr).2.2 u hw
  filter_upwards [hi r u hr hw,hv'.2.2.1] with t ht herr
  let w := move r u t
  have hr₁ : ContinuousOn (Fast.source p i) B.d.closed :=
    (continuous_const.mul (Annulus.lap_reg he).continuous).continuousOn
  have hr₂ : ContinuousOn (slowSource p i) B.d.closed :=
    (continuous_const.mul (Annulus.lap_reg hf).continuous).continuousOn
  have hr₀ : ContinuousOn (PulsePrep.err p B.d A₀ i j (p.H i) w) B.d.closed :=
    fun _ hx => (herr _ hx).continuousAt.continuousWithinAt
  have hn := positive hh i
  apply ContinuousMap.ext
  intro x
  simp only [normalized,source,rest,trial,Fast.drive,slow,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,ContinuousMap.add_apply,smul_eq_mul]
  rw [evaluate ht.slice.error,← restrict_real (B := B) hr₀ x,
    ← restrict_real (B := B) hr₁ x,← restrict_real (B := B) hr₂ x,
    q.split (PulsePrep.middle hh i) hr hw t x.property j,div_self (hh.1 i).ne',one_mul,
    ← ratio hh i]
  simp only [Fast.source,PulsePrep.fast,slowSource,Pi.smul_apply,smul_eq_mul,w]
  field_simp
  ring


end Corner.Slope
