module
public import Resonant.RankOne.RealSequence
public import Resonant.RankOne.Perturb
public import Resonant.Scalar.Uniform
public import Resonant.Scalar.Time
public import Corner.Separation

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

def finish {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (χ : RealChart N) (P : ℝ → ScalarModel.Param A) (S : Line) : ScalarChart N :=
  ⟨χ,ScalarModel.realFamily P S,ScalarModel.scaleFamily P⟩

section
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {P : ℝ → ScalarModel.Param A} {S : Line} {χ : RealChart N} {l β : ℝ}

structure CompletionAt (d : Data N) (U : Family N) (H₀ t a r l β : ℝ)
    (χ : RealChart N) (P : ℝ → ScalarModel.Param A) (S : Line) : Prop where
  domain : ScalarModel.Domain (P t) a (S t) r l β
  par : ContDiffAt ℝ ∞ P t
  vert : ContDiffAt ℝ ∞ S t
  smooth : ContDiffAt ℝ ∞ χ.m t
  minimum : χ.m t = ScalarModel.minimum P S t
  graph : ∀ x : ℝ, |x| ≤ r → ScalarGraph d U H₀ t x χ
  coord : ∀ x : ℝ, |x| ≤ r → χ.Y t x = (ScalarModel.form A).out (P t) a (S t) x
  left : ∀ x : ℝ, |x| ≤ r → (ScalarModel.form A).back (P t) a (S t) (χ.Y t x) = x
  eigen : ∀ y : ℝ, |y| ≤ β →
    let x := (ScalarModel.form A).back (P t) a (S t) y
    let h := timeH H₀ t
    OnlyLevel d h (lift U h (χ.w t x)) (l/3) (ScalarModel.mu (P t) (S t) y)

lemma graph_spectrum (L T p b : ℝ)
    (h : ∀ t ∈ timeBox H₀ p, CompletionAt d U H₀ t a (H₀^T) (H₀^L) (H₀^b) χ P S) :
    GraphSpectrum d U H₀ L T p b (finish χ P S) (ScalarModel.analyticFamily P S) := by
  intro t ht
  have hc := h t ht
  have hd := hc.domain
  have he : |χ.m t| < (H₀^b)^2/2 := by rw [hc.minimum]; exact hd.bound
  have reg := fun z hz => hd.smooth hc.par hc.vert (z := z) (le_of_lt hz)
  refine ⟨(ScalarModel.series A).diskAt hd.vertical hd.inside.le rfl hd.center.zero hc.smooth reg,
    (ScalarModel.series A).splitScale hd.vertical hd.inside.le hd.radius rfl hd.center.zero
      (g := (ScalarModel.form A).value) hc.minimum he hd.center.factor rfl (hd.smooth_scale hc.par),
    reg,?_⟩
  intro y hy
  have hl := hd.line y hy.le
  let x := (ScalarModel.form A).back (P t) a (S t) y
  have hx : |x| ≤ H₀^T := hl.preimage.le
  have hxy : χ.Y t x = y := (hc.coord _ hx).trans (hl.recover hd.horizontal hd.vertical)
  have hg := hc.graph x hx
  have hu : Same d (χ.u t y) (lift U (timeH H₀ t) (χ.w t x)) := by
    rw [← hxy]
    exact hg.2.2.2.2.2.2.2.2.2.2
  refine ⟨hl.real_level,x,⟨hx,hxy,hg,hu,hc.eigen _ hy.le⟩,?_⟩
  rintro z ⟨hz,hz',_⟩
  change χ.Y t z = y at hz'
  have hh := hc.left z hz
  rw [hz'] at hh
  exact hh.symm
end

def scalarChart (B : Base N) (U : Family N) (i : ℕ) (H₀ δ : ℝ)
    (F : Family N) (W : ℝ × ℝ → Field N) :=
  finish (realChart B U i H₀ δ F W) (params B U i H₀ δ) (spanY B U i H₀ δ)

def continuation (B : Base N) (U : Family N) (i : ℕ) (H₀ δ : ℝ) :=
  ScalarModel.analyticFamily (params B U i H₀ δ) (spanY B U i H₀ δ)

end Corner.RankOne
