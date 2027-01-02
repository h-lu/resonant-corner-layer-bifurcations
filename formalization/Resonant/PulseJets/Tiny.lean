module
public import Resonant.PulseJets.Uniform

@[expose] public noncomputable section
namespace Corner.PulseJets
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
open PulseInput
variable {Z Z' f₀' g₀' : ι → X B} {γ₀ : ℝ} {flat : Bool}

open PulseTrack Corner.Germ
variable {δ₀ : ℝ} {ξ : ℝ × ℝ}

variable {X₀ : ι → ℝ}

open PulseWindow
variable {w₀ : (ℝ × ℝ) × ℝ}

open PulseBox
variable {s₁ : ℝ × ℝ} {u₀ : (ℝ × ℝ) × ℝ}

open PulsePanel
variable {W₁ : ℝ × ℝ → Field N} {Φ₀ : Family N}

variable {D₀ : Values B} {Z₂ : ℝ → Values B} {G₂ : Sections N} {η₀ : Field N}

open PulseReal FirstTrace
variable {ξ₀ : ι → E N}
  {L₀ : (x : ι) → PulseReal.Bundle B V W₀ p A₀ J γ K T pwr (I x) (π₀ x)}


variable (b₀ : PulseReal.Bundle B V W₀ p A₀ J γ K T pwr i j₀)
include b₀
lemma derivative (ht : t ∈ timeBox (p.H i) pwr) (hy : y ∈ B.d.closed) :
    let χ := real B V W₀ p A₀ J K T pwr i (alongControl j₀ 0)
    let d := onLine B V W₀ p A₀ J i j₀ (t,0)
    deriv (fun x => χ.z t x y) 0 = PulseBox.tail d (p.H i^K) ⟨y,hy⟩ := by
  let d := onLine B V W₀ p A₀ J i j₀ (t,0)
  let χ := real B V W₀ p A₀ J K T pwr i (alongControl j₀ 0)
  have hp := b₀.patch.small.1
  have hs := b₀.patch.around.self_of_nhds.selected t ht
  have hj := (PulseWindow.valid (b₀.ready t ht).entry).2.2
  have hg : ∀ᶠ x in 𝓝 (0:ℝ), d.valid (p.H i ^ K) x :=
    (abs_near (by rw [abs_zero]; exact Real.rpow_pos_of_pos hp T)).mono fun x hx =>
      hj.good x hx
  have he : (fun x => χ.z t x y) =ᶠ[𝓝 (0:ℝ)]
      fun x => (d.profile (p.H i^K) x - x • d.vec) ⟨y,hy⟩ := by
    have h0 : (0:ℝ) ∈ timeBox (p.H i) (T+1) :=
      abs_le.mp (abs_zero.le.trans (Real.rpow_nonneg hp.le _))
    filter_upwards [hs.2.2 _ h0] with x hx
    exact (hx.1.sub (hs.1.smul x)) ⟨y,hy⟩
  exact he.deriv_eq.trans (PulseBox.correction_deriv d hg _)

include q₀
lemma tiny (hf : precision p i ≤ c)
    (hg : ∀ t ∈ timeBox (p.H i) pwr,
      let d := onLine B V W₀ p A₀ J i j₀ (t,0)
      ‖d.err‖ ≤ c ∧ ‖d.profile (p.H i^K) 0‖ ≤ c ∧ ‖PulseBox.tail d (p.H i^K)‖ ≤ c) :
    RealSmall B.d.Ω (p.H i) pwr (pulsePath p B.d A₀
      (initial B V W₀ p A₀ J K T pwr) i j₀) c := by
  have hp := b₀.patch.small.1
  constructor
  · change |level B (lineBase V W₀ i j₀) (J i) (timeH (p.H i) 0)| ≤ c
    rw [time_zero]
    exact (PulseTrack.center q₀ _ _).2.trans hf
  intro t ht y hy
  let x : B.d.closed := ⟨y,hy⟩
  have hz := (PulseWindow.valid (b₀.ready _ ht).entry).1
  have he := (err_lift q₀ b₀.patch.band j₀ _ hz).1
  have h0 : (0:ℝ) ∈ timeBox (p.H i) (T+1) :=
    abs_le.mp (abs_zero.le.trans (Real.rpow_nonneg hp.le _))
  have hw := ((b₀.patch.around.self_of_nhds.selected t ht).2.2 _ h0).self_of_nhds.1
  obtain ⟨h₁,h₂,h₃⟩ := hg t ht
  refine ⟨?_,?_,?_⟩
  · change |resAt B p A₀ i j₀ (t,0) x| ≤ c
    rw [he x,← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans h₁
  · let G := chosen B V W₀ p A₀ J K T pwr i (alongControl j₀ 0)
    change |(G.2 (t,0) - (0:ℝ) • G.1 t) x| ≤ c
    rw [zero_smul,sub_zero]
    unfold G
    rw [hw x,← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans h₂
  · apply (congrArg (fun r : ℝ => |r|) (derivative b₀ ht hy)).le.trans
    rw [← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans h₃


end Corner.PulseJets
