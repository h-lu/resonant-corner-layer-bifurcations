module
public import Resonant.PulseJets.Orders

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


def Size {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : ℝ → M → ℝ) (n : ℕ) (x : M) (c : ℝ) :=
  ‖iteratedFDeriv ℝ n (Function.uncurry f) ((0:ℝ),x)‖ ≤ c

variable (b₀ : PulseReal.Bundle B V W₀ p A₀ J γ K T pwr i j₀)

structure Estimate (b₀ : PulseReal.Bundle B V W₀ p A₀ J γ K T pwr i j₀)
    (n : ℕ) (t a : ℝ) (x : E N) (c : ℝ) : Prop where
  z : Size (fieldZ B p A₀ i j₀) n (t,x) c
  e : Size (fieldE B p A₀ i j₀) n (t,x) c
  b : Size (fieldB B V W₀ p J i j₀) n t c
  v : Size b₀.patch.mode n (t,x) c
  w : Size b₀.patch.correction n ((t,a),x) c
  g : Size (fieldG B V W₀ p A₀ J K i j₀) n (t,a) c

lemma Orders.bound (h : Orders B V W₀ p A₀ J γ K T pwr R I π₀ L₀ σ X₀ ξ₀ n) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in R.l, Estimate (L₀ i) n (σ i) (X₀ i) (ξ₀ i)
      (C*(R.h i)^(-C)) := by
  filter_upwards [RealBounds.limit h.z,RealBounds.limit h.e,RealBounds.limit h.b,
    RealBounds.limit h.v,RealBounds.limit h.w,RealBounds.limit h.g] with C hz he hb hv hw hg
  filter_upwards [hz,he,hb,hv,hw,hg] with i hz he hb hv hw hg
  exact ⟨hz,he,hb,hv,hw,hg⟩

def Samples (b₀ : PulseReal.Bundle B V W₀ p A₀ J γ K T pwr i j₀) (n : ℕ) (c : ℝ) :=
  ∀ t a x, InBox (p.H i) pwr T t a B x → Estimate b₀ n t a x c

lemma extension_refl {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : ℝ → M → ℝ} {S : Set M}
    (hs : ∀ᶠ a in 𝓝 (0:ℝ), ∀ z ∈ S, ContDiffAt ℝ ∞ (Function.uncurry f) (a,z)) :
    Extension S f f := by
  filter_upwards [hs] with a h
  refine ⟨fun _ _ => rfl,fun z hz => ⟨?_,h z hz⟩⟩
  exact (h z hz).comp (f := fun w => (a,w)) z (contDiffAt_const.prodMk contDiffAt_id)

include b₀ q₀

lemma coeff_ext : Extension (timeBox (p.H i) pwr ×ˢ B.d.closed)
    (fieldZ B p A₀ i j₀) (fieldZ B p A₀ i j₀) := by
  apply extension_refl
  filter_upwards [b₀.patch.around] with a ha z hz
  have hh := (PulseWindow.valid (b₀.patch.main (ha.1 _ hz.1))).1
  exact ((lift_Z q₀ b₀.patch.band j₀ _ hh).2 _ hz.2).comp
    (f := two (E N)) (a,z) (two (E N)).contDiff.contDiffAt

lemma err_ext : Extension (timeBox (p.H i) pwr ×ˢ B.d.closed)
    (fieldE B p A₀ i j₀) (fieldE B p A₀ i j₀) := by
  apply extension_refl
  filter_upwards [b₀.patch.around] with a ha z hz
  have hh := (PulseWindow.valid (b₀.patch.main (ha.1 _ hz.1))).1
  exact ((err_lift q₀ b₀.patch.band j₀ _ hh).2 _ hz.2).comp
    (f := two (E N)) (a,z) (two (E N)).contDiff.contDiffAt

lemma eig_ext : Extension (timeBox (p.H i) pwr)
    (fieldB B V W₀ p J i j₀) (fieldB B V W₀ p J i j₀) := by
  apply extension_refl
  filter_upwards [b₀.patch.around] with a ha t ht
  exact (eigen_reg q₀ b₀.patch.band (b₀.patch.main (ha.1 _ ht))).comp
    (f := switch) (a,t) switch.contDiff.contDiffAt

lemma scalar_ext : Extension (timeBox (p.H i) pwr ×ˢ timeBox (p.H i) (T+1))
    (fieldG B V W₀ p A₀ J K i j₀) (fieldG B V W₀ p A₀ J K i j₀) := by
  apply extension_refl
  filter_upwards [b₀.patch.around] with a ha z hz
  exact (graph_reg q₀ b₀.patch.band (b₀.patch.full (ha.2 _ hz.1 _ hz.2))).2.comp
    (f := two ℝ) (a,z) (two ℝ).contDiff.contDiffAt


end Corner.PulseJets
