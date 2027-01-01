module
public import Resonant.PulseMixed.Time

@[expose] public noncomputable section
namespace Corner.PulseMixed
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
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : PulseMatch.Setting v B.d p R₁ W₁)

open PulseMatch
variable {G₀ G₁ : ℕ → ℝ → Controls → Field N} {m₀ : ℕ}


def Tested (d : Data N) (P : Controls → Field N) (f : Field N) :=
  (∃ r, Box r ∧ f = P r) ∨
    ∃ r u, Box r ∧ Box u ∧ FieldVariation d d.closed (fun t => P (move r u t)) f

lemma Tested.jets (hd : Geometry d) (hf : Tested d P f) (hp : SquareJet d P k a) :
    Smooth d.closed f ∧ ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k f x‖ ≤ a := by
  rcases hf with ⟨r,hr,rfl⟩|⟨r,u,hr,hu,hv⟩
  · exact ⟨(hp r hr).1,(hp r hr).2.1⟩
  obtain ⟨w,hw,hb⟩ := (hp r hr).2.2 u hu
  have he : EqOn f w d.closed := fun x hx => (hv.2.1.1 x hx).unique (hw.2.1.1 x hx)
  refine ⟨hv.1,fun x hx => ?_⟩
  rw [FirstTrace.on_closure (FirstTrace.closed hd) hv.1 hw.1 he k hx]
  exact hb x hx

lemma Tested.bound (hf : Tested d P f) (hx : x ∈ d.closed)
    (hp : Bound (fun r => P r x) a) : |f x| ≤ a := by
  rcases hf with ⟨r,hr,rfl⟩|⟨r,u,hr,hu,hv⟩
  · exact (Bound.real.mp hp r hr).1
  obtain ⟨b,hb,he⟩ := (hp r hr).2 u hu
  rw [(hv.2.1.1 x hx).unique hb]
  simpa only [Real.norm_eq_abs] using he

lemma to_square (hp : SquareJet d P 0 a)
    (hb : ∀ f, Tested d P f → ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k f x‖ ≤ b) :
    SquareJet d P k b := by
  intro r hr
  refine ⟨(hp _ hr).1,hb _ (.inl ⟨r,hr,rfl⟩),fun u hu => ?_⟩
  obtain ⟨w,hw,_⟩ := (hp _ hr).2.2 _ hu
  exact ⟨w,hw,hb w (.inr ⟨r,u,hr,hu,hw⟩)⟩

def samples (d : Data N) (H : ℕ → ℝ) (G : ℕ → ℝ → Controls → Field N)
    (i : ℕ) : Set (Field N) := {f | ∃ h ∈ grid H i, Tested d (G i h) f}

lemma sample_bounds (hd : Geometry d) (hh : Down H) (hp : Envelope d H k G₀) :
    Spatial (across (centers hh) (samples d H G₀)) false d k Prod.snd := by
  obtain ⟨C,hC,hb⟩ := hp.standard hh
  refine ⟨fun z => C*(H z.1)^(-C),⟨C,hC,-C,.of_forall fun z => ⟨?_,le_rfl⟩⟩,over_iff.mpr ?_⟩
  · exact mul_nonneg hC.le (Real.rpow_nonneg (hh.1 z.1).le _)
  filter_upwards [hb] with i hi f hf
  obtain ⟨h,ht,hw⟩ := hf
  exact (hw.jets hd (hi h ht)).2


end Corner.PulseMixed
