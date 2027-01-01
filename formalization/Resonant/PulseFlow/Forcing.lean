module
public import Resonant.PulseFlow.Motion

@[expose] public noncomputable section
namespace Corner.PulseFlow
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

abbrev track (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N) :=
  Function.uncurry (pulsePath p B.d A₀ Ξ)

abbrev window (hh : Down p.H) (P : ℝ) := during (indexed hh ControlLine) P

abbrev atTime (p : Pulses N) (z : (ℕ × ControlLine) × ℝ) :=
  timeH (p.H z.1.1) z.2

abbrev frame (_p : Pulses N) (Ξ : ℕ → Controls → ScalarChart N) (z : (ℕ × ControlLine) × ℝ) :=
  (Ξ z.1.1 (alongControl z.1.2 0)).ψ z.2

lemma quiet {x₁ : B.d.closed} (h : ∀ᶠ a in 𝓝 (0:ℝ), Z₁ a x₁ = c)
    (hd : DifferentiableAt ℝ Z₁ 0) : deriv Z₁ 0 x₁ = 0 := by
  have hi := (ContinuousMap.evalCLM ℝ x₁).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
  exact hi.unique ((hasDerivAt_const 0 c).congr_of_eventuallyEq h)

variable (q₀ : Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
  (s : Paths B (indexed hh ControlLine) p.L γ T pwr (track B p A₀ Ξ))
include q₀ s

lemma localized_frame (hv : Calibrated v) :
    FlatOnSet (window hh pwr) (fun z => B.d.closed \ coreTube B.d D (atTime p z))
      (frame p Ξ) := by
  let R := indexed hh ControlLine
  let G := fun z : (ℕ × ControlLine) × ℝ => base V W₀ z.1.1 (alongControl z.1.2 0)
  have ht := times_small R s.power
  have ha : Tendsto (fun z => raw (track B p A₀ Ξ) z 0) (during R pwr).l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun z => (during R pwr).h z ^ p.L)
    · refine over_iff.mpr ?_
      filter_upwards [s.slices] with i hi t ht
      have h := (hi.self_of_nhds t ht).center
      exact h.le.trans (div_le_self (Real.rpow_nonneg (hh.1 i.1).le _) (by norm_num))
    exact (during R pwr).rpow q₀.exponent
  apply localized (Y := G) hv q₀.label q₀.baseline.ref
    (time_down (R := during R pwr) ht) ha _ s.line.vec
  have hb := band_time (R := during R pwr) ht
  have he := RingGap.regular B q₀.baseline.ref.1 (Isolate.move (R := during R pwr) ht)
  refine over_iff.mpr ?_
  filter_upwards [s.slices,over_iff.mp hb,over_iff.mp he] with i hs h₁ h₂ t h
  have hi := hs.self_of_nhds t h
  have hw : Box (alongControl i.2 0) := by
    rw [alongControl,move_zero]
    exact i.2.1.2
  have h₀ := h₁ t h
  exact ⟨h₀.2,(at_base q₀.past q₀.terms h₀ (h₂ t h) _).field,
    path_size q₀.past (hh.1 i.1) h₀ hw,
    (PulseLine.mode q₀.past _ h₀).mp hi.frame.2.2.1,hi.vec_real⟩



theorem forcing (hv : Calibrated v) :
    SourceFlat B (indexed hh ControlLine) (track B p A₀ Ξ) pwr := by
  refine multiply (localized_frame q₀ s hv)
    (over_iff.mpr (s.slices.mono fun i hi t ht => (hi.self_of_nhds t ht).vec_real))
    (s.potential 0).base.var ?_
  refine over_iff.mpr ?_
  have ht := times_small (indexed hh ControlLine) s.power
  filter_upwards [s.slices,over_iff.mp (band_time (R := window hh pwr) ht),
    over_iff.mp (s.potential 0).base.diff] with i hs ht hd t h x hx
  exact quiet (hs.mono fun _ hi => silent q₀.past q₀.label (ht t h) (hi t h) hx)
    (hd t h).differentiableAt

omit s in
theorem rapid (hv : Calibrated v) (ch : Charts B p A₀ Ξ γ T pwr) :
    ∀ᶠ P : ℝ in atTop,
      Cost (window q₀.built.1 P) true (fun z => deriv (raw (track B p A₀ Ξ) z) 0) ∧
      Cost (window q₀.built.1 P) true (fun z => deriv (direction B (track B p A₀ Ξ) z) 0) := by
  have h := Separation.paths (B := B) q₀.built.1 ch.1 ch.2
  filter_upwards [stable h,eventually_ge_atTop pwr] with P hd hp
  have hs := Separation.shorten h.toPaths hp
  exact motion hs hd (forcing q₀ hs hv)


end Corner.PulseFlow
