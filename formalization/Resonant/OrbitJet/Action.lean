module
public import Resonant.Rotary.Reduction
public import Resonant.Locality.Inner
public import Resonant.NormalODE.Spectrum

@[expose] public noncomputable section
namespace Corner.OrbitJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Outside Zoom Locality Flatten
variable {N i j k n : ℕ} {x y z : E N} {d : Data N} {D : Set (E N)}
  {f p : Field N} {U V : Family N} {W : Coeff N} {v : Normal}
  {a b c h t s r K : ℝ} {g : E N ≃ₗᵢ[ℝ] E N}
  {ι : Type} {l : Filter ι} {τ : ι → ℝ} {X : ι → E N}

structure Action (d : Data N) (D : Set (E N)) (g : E N ≃ₗᵢ[ℝ] E N) : Prop where
  closed : ∀ x ∈ d.closed, g x ∈ d.closed
  label : ∀ x, g x ∈ D ↔ x ∈ D
  mean : ∀ x, d.p (g x) = d.p x
  gap : ∀ x, d.q (g x) = d.q x
  boundary : ∀ u, Neumann d u → Neumann d (u ∘ g)

def pull (U : Family N) (g : E N ≃ₗᵢ[ℝ] E N) : Family N := fun h => U h ∘ g

namespace Action
variable (H : Action d D g)
include H

lemma surface (hy : y ∈ d.surface) : g y ∈ d.surface :=
  ⟨H.closed _ hy.1,(H.gap _).trans hy.2⟩

lemma smooth (hf : Smooth d.closed f) : Smooth d.closed (f ∘ g) :=
  fun y hy => (hf _ (H.closed _ hy)).comp y g.contDiff.contDiffAt

lemma classical (hf : ClassicalField d f) : ClassicalField d (f ∘ g) :=
  ⟨fun y hy => (hf.1 _ (H.closed _ hy)).comp y g.contDiff.contDiffAt,H.boundary _ hf.2⟩

lemma gradient (y : E N) : _root_.gradient d.q (g y) = g (_root_.gradient d.q y) := by
  have he : d.q ∘ g = d.q := funext H.gap
  have h := Rotary.gradient_map g d.q y
  rw [he] at h
  exact (g.apply_symm_apply _).symm.trans (congrArg g h).symm

lemma kappa (y : E N) : d.κ (g y) = d.κ y := by
  rw [Data.κ,H.gradient,g.norm_map]
  rfl

lemma normal (y : E N) : d.normal (g y) = g (d.normal y) := by
  rw [Data.normal,H.kappa,H.gradient,Data.normal,map_smul]

lemma move (y : E N) (r : ℝ) : g (d.atR y r) = d.atR (g y) r := by
  rw [Data.atR,Data.atR,map_add,map_smul,H.normal]

lemma value (hd : Geometry d) (hD : Label d D) (hy : y ∈ d.surface) :
    W₀ v d D (g y) = W₀ v d D y := by
  rw [W_value hd hD (H.surface hy),W_value hd hD hy,H.kappa]
  simp only [H.label]

lemma state (h : ℝ) (x : E N) : stateAt d (pull U g) h x = stateAt d U h (g x) := by
  simp only [stateAt,pull,Function.comp_apply,H.mean]

lemma res (h : ℝ) (x : E N) : residual d (pull U g) h x = residual d U h (g x) := by
  simp only [residual,F,pull,ShellPerturb.lap_comp g,Function.comp_apply,H.mean,H.gap]

end Action

lemma full (d : Data N) : Label d d.surface :=
  ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩

end Corner.OrbitJet
