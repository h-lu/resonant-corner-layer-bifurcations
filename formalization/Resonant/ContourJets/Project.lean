module
public import Resonant.ContourJets.Vector

@[expose] public noncomputable section
namespace Corner.ContourJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {R : Regime ι} {a : ι → X} {F : ι → X → Y} {n k : ℕ} {b : Bool}
  {f g d : ι → X → ℝ} {ξ : ι → X → ℂ} {S : Scale} {T : ι → X → Op S}

open Variation PairResolvent
open scoped Real
variable {U : ι → X → Meridian.H}

structure Guard (R : Regime ι) (a : ι → X) (T : ι → X → Op S) (f g : ι → X → ℝ) : Prop where
  good : ∀ᶠ i in R.l, ∀ θ, (PairContour.form (T i (a i))
    ((f i (a i):ℂ) + point (g i (a i)) θ)).IsInvertible
  price : ∀ θ : ι → ℝ, Cost R false (fun i => (PairContour.form (T i (a i))
    ((f i (a i):ℂ) + point (g i (a i)) (θ i))).inverse)

lemma controlled (ht : Path R a false n T) (hf : Path R a false n f)
    (hg : Path R a false n g) (hu : Path R a b n U) (hi : Guard R a T f g)
    (he : ∀ᶠ i in R.l, Regular (T i) (a i) ∧ Regular (f i) (a i) ∧
      Regular (g i) (a i) ∧ Regular (U i) (a i)) :
    Path R a b n (fun i p => project (T i p) (f i p) (g i p) (U i p)) := by
  have hj := (he.and hi.good).mono fun _ ⟨⟨h₀,h₁,h₂,h₃⟩,h₄⟩ => regular h₀ h₁ h₂ h₃ h₄
  refine Run.clm (cmul (Run.const R a n ((2*π:ℂ)⁻¹)) (integrate (n := n) (b := b) hj ?_))
    ((J S.A).restrictScalars ℝ)
  intro θ _
  exact cmul (point_path hg θ).neg
    (solve (form ht (on_path hf hg θ)) (hi.good.mono fun i h => h (θ i)) (hi.price θ)
      (hu.clm ((dual S).restrictScalars ℝ)))

lemma factor_cost {A B D : ι → ℝ} (ha : Cost R false (fun i => (A i)⁻¹))
    (hb : Cost R false B) (hd : Cost R false D) :
    Cost R false (fun i => factor (A i) (B i) (D i)) := by
  simp only [PairResolvent.factor,sq]
  exact (Cost.const R 1).add (ha.mul ((Cost.const R 1).add (hb.mul (hd.mul hd))))

lemma guard {ρ h : ι → ℝ} (hf : Path R a false n f) (hg : Path R a false n g)
    (hc : Cost R false (fun i => (coercive (ρ i) (h i))⁻¹))
    (hh : Cost R false (fun i => ((h i)^2)⁻¹))
    (hs : ∀ᶠ i in R.l, ∀ θ, Safe (T i (a i)) (ρ i) (h i)
      ((f i (a i):ℂ) + point (g i (a i)) θ)) : Guard R a T f g := by
  refine ⟨hs.mono fun _ h θ => (h θ).inv,fun θ => ?_⟩
  have hb := (Cost.const R |S.d|).add (Isolate.norm_cost (on_path hf hg θ).val)
  apply Cost.of_le (factor_cost hc hb (factor_cost hc hb hh))
  filter_upwards [hs] with i hi
  exact (hi (θ i)).bound.trans (le_abs_self _)

end Corner.ContourJets
