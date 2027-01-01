module
public import Resonant.PulseJets.Bounds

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


include q₀
theorem first (b₀ : PulseReal.Bundle B V W₀ p A₀ J γ K T pwr i j₀)
    (h : Samples b₀ n c) (h' : Samples b₀ (n+1) c) :
    RealJetBounds B.d.Ω (p.H i) (T+1) pwr
      (pulsePath p B.d A₀ (initial B V W₀ p A₀ J K T pwr) i j₀) n c := by
  have hp := b₀.patch.small.1
  have ht := FirstTrace.interval hp pwr
  have hs := ht.prod (FirstTrace.closed B.ok)
  have ha := ht.prod (FirstTrace.interval hp (T+1))
  have hj := ha.prod (FirstTrace.closed B.ok)
  have hs' : IsCompact (timeBox (p.H i) pwr ×ˢ B.d.closed) := isCompact_Icc.prod B.ok.compact
  have ha' : IsCompact (timeBox (p.H i) pwr ×ˢ timeBox (p.H i) (T+1)) :=
    isCompact_Icc.prod isCompact_Icc
  have h0 : (0:ℝ) ∈ timeBox (p.H i) (T+1) := abs_le.mp
    (abs_zero.le.trans (Real.rpow_nonneg hp.le _))
  obtain ⟨y,hy⟩ := B.ok.interior_nonempty
  have hy' : y ∈ B.d.closed := subset_closure hy
  refine ⟨(coeff_ext q₀ b₀).bound hs hs' ?_ ?_,(err_ext q₀ b₀).bound hs hs' ?_ ?_,
    (eig_ext q₀ b₀).bound ht isCompact_Icc ?_ ?_,b₀.patch.mode_ext.bound hs hs' ?_ ?_,
    b₀.patch.correction_ext.bound hj (ha'.prod B.ok.compact) ?_ ?_,
    (scalar_ext q₀ b₀).bound ha ha' ?_ ?_⟩
  · exact fun z hz => (h _ _ _ ⟨hz.1,h0,hz.2⟩).z
  · exact fun z hz => (h' _ _ _ ⟨hz.1,h0,hz.2⟩).z
  · exact fun z hz => (h _ _ _ ⟨hz.1,h0,hz.2⟩).e
  · exact fun z hz => (h' _ _ _ ⟨hz.1,h0,hz.2⟩).e
  · exact fun t ht => (h _ _ _ ⟨ht,h0,hy'⟩).b
  · exact fun t ht => (h' _ _ _ ⟨ht,h0,hy'⟩).b
  · exact fun z hz => (h _ _ _ ⟨hz.1,h0,hz.2⟩).v
  · exact fun z hz => (h' _ _ _ ⟨hz.1,h0,hz.2⟩).v
  · exact fun z hz => (h _ _ _ ⟨hz.1.1,hz.1.2,hz.2⟩).w
  · exact fun z hz => (h' _ _ _ ⟨hz.1.1,hz.1.2,hz.2⟩).w
  · exact fun z hz => (h _ _ _ ⟨hz.1,hz.2,hy'⟩).g
  · exact fun z hz => (h' _ _ _ ⟨hz.1,hz.2,hy'⟩).g


end Corner.PulseJets
