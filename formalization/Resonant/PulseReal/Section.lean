module
public import Resonant.PulsePanel.Extension

@[expose] public noncomputable section
namespace Corner.PulseReal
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
variable {P₀ : Patch B V W₀ p A₀ J γ K T pwr i j₀}
  {W₁ : ℝ × ℝ → Field N} {Φ₀ : Family N}

variable {D₀ : Values B} {Z₂ : ℝ → Values B} {G₂ : Sections N} {η₀ : Field N}


/-- The linear operator is computed on the original background. Its
right side uses the residual of the changed mean and adjusted field. -/
structure Equation (B : Base N) (η : Field N) (U V : Family N) (h : ℝ)
    (d : Values B) : Prop where
  reg : At B V h
  line : ∃ κ, LineAt h (potential B V h) d.eig d.vec κ
  inv : d.op = right h (potential B V h) d.eig d.vec
  shift : ∀ f, Corner.P (B.d.mean η) h (U h) f = Corner.P B.d h (V h) f
  smooth : Smooth B.d.closed (residual (B.d.mean η) U h)
  res : Realizes B (residual (B.d.mean η) U h) d.err

namespace Equation
variable (hs : Equation B η₀ U V h D₀)
include hs

lemma unit : pair B D₀.vec D₀.vec = 1 := hs.line.choose_spec.unit

lemma fixed (hg : D₀.valid δ₀ r) :
    FixedGraph (right h (potential B V h) D₀.eig D₀.vec)
      D₀.vec D₀.err r (D₀.profile δ₀ r) := by
  rw [← hs.inv]
  exact solves_graph hg

lemma orth (hg : D₀.valid δ₀ r) :
    pair B D₀.vec (D₀.profile δ₀ r - r • D₀.vec) = 0 := by
  rw [map_sub,map_smul,smul_eq_mul,hs.unit,hs.line.choose_spec.amplitude (hs.fixed hg),
    mul_one,sub_self]

lemma acts (hg : D₀.valid δ₀ r) :
    Acts h hs.reg.spectrum.base (D₀.profile δ₀ r)
      (D₀.scalar δ₀ r • D₀.vec - (D₀.err + D₀.profile δ₀ r ^ 2)) :=
  hs.line.choose_spec.projected hs.reg.potential (hs.fixed hg)

lemma classical (hg : D₀.valid δ₀ r) (hp : Realizes B ψ D₀.vec)
    (hψ : ClassicalField B.d ψ) (he : Realizes B f (D₀.profile δ₀ r))
    (hf : Smooth B.d.closed f) : ClassicalField B.d f := by
  let l := D₀.scalar δ₀ r
  let g := fun y => l * ψ y - (residual (B.d.mean η₀) U h y + f y ^ 2)
  have hr : ∀ y ∈ B.d.closed, ContDiffAt ℝ 1 g y := by
    intro y hy
    exact (contDiffAt_const.mul ((hψ.1 _ hy).of_le (by decide))).sub
      (((hs.smooth _ hy).add ((hf _ hy).pow 2)).of_le (by simp))
  have hm : Realizes B g (l • D₀.vec - (D₀.err + D₀.profile δ₀ r ^ 2)) := by
    intro y
    simp only [g,hp y,hs.res y,he y,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,ContinuousMap.pow_apply]
  obtain ⟨w,hw,hv,_⟩ := (hs.acts hg).classical hs.reg.pos hs.reg.field
    hs.reg.spectrum.base_eq hr hm
  exact field_congr hw (Realizes.eq hv he) (fun _ hy => (hf _ hy).of_le (by simp))

lemma project (hg : D₀.valid δ₀ r) (hp : Realizes B ψ D₀.vec)
    (he : Realizes B f (D₀.profile δ₀ r)) (hf : ClassicalField B.d f) :
    D₀.scalar δ₀ r = Pairing (B.d.mean η₀) ψ (projectedField (B.d.mean η₀) U h f) ∧
    ∀ y ∈ B.d.closed, projectedField (B.d.mean η₀) U h f y = D₀.scalar δ₀ r * ψ y := by
  have ht := hs.reg.spectrum.action hf he (hs.acts hg)
  have hh : Realizes B (projectedField (B.d.mean η₀) U h f) (D₀.scalar δ₀ r • D₀.vec) := by
    intro y
    simp only [projectedField,hs.shift,Pi.add_apply,ht y,he y,hs.res y,ContinuousMap.sub_apply,
      ContinuousMap.add_apply,ContinuousMap.pow_apply]
    abel
  refine ⟨?_,fun y hy => (hh ⟨y,hy⟩).trans ?_⟩
  · change _ = Pairing B.d _ _
    rw [← pair_rep hp hh,map_smul,hs.unit,smul_eq_mul,mul_one]
  · exact congrArg (D₀.scalar δ₀ r * ·) (hp ⟨_,hy⟩).symm

end Equation


end Corner.PulseReal
