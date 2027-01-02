module
public import Resonant.OperatorJets.Open

@[expose] public noncomputable section
namespace Corner.OperatorJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {R : Regime ι} {a : ι → X} {F : ι → X → Y} {n k : ℕ} {b : Bool}
  {f g d : ι → X → ℝ} {ξ : ι → X → ℂ} {S : Scale} {T : ι → X → Op S}
open Orbit Strip ContourJets
open scoped BoundedContinuousFunction
variable {q : Strip.Plane} {p : ι → Strip.Plane} {U : ι → X → Strip.Plane → ℝ}
  {I : Set ℝ} {A ρ h r : ℝ} {t : Param} {i j : Axis} {m : ℕ}
  {v : Normal} {P : Revolution} {B : ShapeStrip.Block v P}
variable {D : ι → X → Strip.Plane} {W : ι → X → Param} {w : X → Param} {l : X → Strip.Plane}
  {M : ι → ℕ} {G : ι → X → (Strip.Plane → ℝ)}

variable [FiniteDimensional ℝ X]

structure DataAt (B : ShapeStrip.Block v P) (R : Regime ι) (a : ι → X)
    (D : ι → X → Strip.Plane) (W : ι → X → Param) : Prop where
  reg : ∀ᶠ k in R.l, B.OpenAt (D k (a k)).1 (D k (a k)).2 ∧
    ContourJets.Regular (D k) (a k) ∧ ContourJets.Regular (W k) (a k)
  zero : ∀ᶠ k in R.l, W k (a k) = 0
  scale : ∀ n, Path R a false n D
  shift : ∀ n, Path R a false n W

def Fields (B : ShapeStrip.Block v P) (S : Scale) (R : Regime ι) (a : ι → X)
    (D : ι → X → Strip.Plane) (W : ι → X → Param) :=
  ∀ i j (p : ι → Strip.Plane) n, Path R a false n
    (fun k x => shifted B S i j (D k) (W k) x (p k))

lemma patch_path (H : DataAt B R a D W) (hf : Fields B S R a D W) (n : ℕ) :
    Path R a false n (fun k x => rotatePatch S (B.Y (D k x).1) (D k x).2 (W k x)) := by
  apply sum
  intro i _
  apply sum
  intro j _
  have hl := H.reg.mono fun _ h => local_field h.1 h.2.1 h.2.2 S i j
  exact entry S i j (H.shift n) H.zero (mult_path hl (fun p => hf i j p n))

theorem moved_path (H : DataAt B R a D W) (hf : Fields B S R a D W)
    (hm : Cost R false (fun i => (M i:ℝ))) (n : ℕ) :
    Path R a false n (fun k => moved B S (M k) (D k) (W k)) := by
  have hρ := (H.scale n).clm (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hh := (H.scale n).clm (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hc := ((hh.mul hρ).pow 2).clm Complex.ofRealCLM
  have ht := ((hh.mul (Run.fixed hm)).pow 2).clm Complex.ofRealCLM
  have hz := fixed ((smooth_square S).comp (smooth_axial S)) (H.shift n) H.zero
  have he := cmul hc (Run.const R a n (Strip.square (Meridian.X S.A)))
  have hb := fixed (smooth_mass S) (H.shift n) H.zero
  exact (((hz.add he).add hb).add (patch_path H hf n)).add
    (cmul ht (Run.const R a n (Meridian.base S)))

end Corner.OperatorJets
