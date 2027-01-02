module
public import Resonant.Plumb.Variation

@[expose] public noncomputable section
namespace Corner.Plumb
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}


variable {P₀ : Pool N} {d₀ : ι → Data N} {x₀ : ι → E N} {G₀ : ι → Data N → Field N}

lemma surface (h : TrialBound P₀ d₀ x₀ w G₀) (hP : ∀ i, d₀ i ∈ P₀.S)
    (hu : ∀ i, x₀ i ∈ (d₀ i).surface)
    (hs : ∀ p : Trial P₀ d₀, PathSmooth (d₀ p.index).surface (p.field G₀)) (j : ℕ) :
    ∃ C > 0, ∀ i, AlongField (d₀ i) (P₀.Y (d₀ i)) (d₀ i).surface (G₀ i)
      (fun f => covNorm (d₀ i) f j (x₀ i)) (C*w i) := by
  obtain ⟨C,hC,hc⟩ := pair_cov (P := P₀) (d₀ := fun p : Trial P₀ d₀ => d₀ p.index)
    (A := fun p => p.field G₀) (u := fun p => x₀ p.index)
    (fun _ => hP _) (fun _ => hu _) h j
  exact ⟨C,hC,assemble_field (K := fun i => (d₀ i).surface)
    (L := fun i f => covNorm (d₀ i) f j (x₀ i))
    (fun p => (hs p).surface (P₀.compact.1 _ (hP _))) hc
    (fun p _ hy => section_smooth (hs p 0 (by simp) _ hy))⟩

def TrialLoss (P : Pool N) (d₀ : ι → Data N) (x₀ : ι → E N) (w q : ι → ℝ)
    (G₀ : ι → Data N → Field N) :=
  Loss (fun p : Trial P d₀ => w p.index) (fun p => q p.index) (fun p => ((0:ℝ),x₀ p.index))
    (fun p => Function.uncurry (p.field G₀))

lemma TrialLoss.closed (h : TrialLoss P₀ d₀ x₀ w q G₀)
    (hP : ∀ i, d₀ i ∈ P₀.S)
    (hs : ∀ p : Trial P₀ d₀, PathSmooth (d₀ p.index).closed (p.field G₀)) (j : ℕ) :
    ∃ C > 0, ∀ i, AlongField (d₀ i) (P₀.Y (d₀ i)) (d₀ i).closed (G₀ i)
      (fun f => ‖iteratedFDeriv ℝ j f (x₀ i)‖) (C*w i*q i^(j+1)) := by
  obtain ⟨C,hC,hc⟩ := Loss.orders h (j+1)
  refine ⟨C,hC,assemble_field (w := fun i => C*w i*q i^(j+1))
    (K := fun i => (d₀ i).closed) (L := fun i f => ‖iteratedFDeriv ℝ j f (x₀ i)‖)
    (fun p => (hs p).closed (P₀.compact.1 _ (hP _))) ?_
    (fun p _ hx => section_smooth (hs p 0 (by simp) _ hx))⟩
  intro p
  have ht := Loss.smooth h p
  have hu := speed_norm (F₁ := p.field G₀) ht j
  rw [exchange ht j] at hu
  exact ⟨(restrict_norm (F₁ := p.field G₀) ht j).trans (hc p j (by omega)),
    hu.trans (hc p (j+1) le_rfl)⟩

end Corner.Plumb
