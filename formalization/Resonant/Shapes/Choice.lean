module
public import Resonant.Shapes.Exhaust

@[expose] public noncomputable section
namespace Corner.Shapes
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f : Revolution} {I K : Set ℝ} {S : ShapeSelection} {T : ShapeBlock} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}


def Analyzed (v : Normal) (f : Revolution) (ρ : ℝ) :=
  TorusFamily f ∧ ρ ∈ f.I ∧ ∃ T, AtShape v f ρ T

lemma all_shapes (h : ∀ f, TorusFamily f → TorusAnalysis v f) :
    ∃ good : Revolution → Set ℝ, (∀ f, TorusFamily f → Full f.I (good f)) ∧
      ∀ f, ∀ ρ ∈ good f, Analyzed v f ρ := by
  have ht (f : Revolution) : ∃ G, (TorusFamily f → Full f.I G) ∧
      ∀ ρ ∈ G, Analyzed v f ρ := by
    by_cases hf : TorusFamily f
    · obtain ⟨S,hs,hg,_⟩ := select (h f hf)
      exact ⟨S.good,fun _ => hg,fun ρ hρ =>
        ⟨hf,(at_shape hs hρ).1,S.atShape ρ,(at_shape hs hρ).2⟩⟩
    exact ⟨∅,fun he => (hf he).elim,by simp⟩
  choose G hg ht' using ht
  exact ⟨G,hg,ht'⟩

lemma ends_of_analysis (h : TorusAnalysis v f)
    (ends : ∀ ρ T, ρ ∈ f.I → AtShape v f ρ T →
      ∀ d : Data 3, ∀ g, Geometry d → d.surface = torus f ρ g → Realizes f ρ g d.q (Lap d.p) →
        ∃ b, WeightNear d (fun _ : Fin 1 => fun x φ => g (rev (T.M ρ) x φ))
          (fun _ => T.M ρ) b ∧ ∀ U, Reference v d d.surface U →
            EndLaw v d U b (T.M ρ) (T.L ρ) (T.ψ ρ)) :
    ShapeEnds v f := by
  obtain ⟨S,hs,_,he⟩ := select h
  refine ⟨S,hs,fun ρ hρ => ?_⟩
  have ht := he _ hρ
  obtain ⟨hm,hw,hc,_,hd,hi,_⟩ := ht
  exact ⟨hm,hw,hc,hd,hi,ends ρ _ (at_shape hs hρ).1 (he _ hρ)⟩


end Corner.Shapes
