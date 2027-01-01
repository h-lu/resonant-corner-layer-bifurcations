module
public import Resonant.Cluster.Neumann
public import Resonant.RankOne.Representative
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Crossing Isolate Up
open LogBounds (ref)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {O : Opens Y} {K : Set Y} {α : Y → ℝ} {H : Y → System B k}
    {A₀ : Y → Frame B k} {f₀ g₀ : Y → X B} {ξ₀ : Y → E k} {ζ₀ : Y → ComplexAmp k}

lemma constant_panel (O : Opens Y) (B : Base N) (hs : Smooth B.d.closed f) (n : ℕ) :
    Panel O B n (fun _ => restricted B hs) :=
  (curve_const B hs n (⊤ : Opens ℝ)).pullPanel (g := fun _ => 0) contDiffOn_const
    (fun _ _ => trivial)

lemma density_panel (O : Opens Y) (β : Weight B) (n : ℕ) :
    Panel O B n (fun _ => β.density) := by
  have hi : Panel O B n (fun _ => β.inv) :=
    constant_panel O B (f := fun x => (β.field x)⁻¹)
      (fun x hx => (β.smooth _ hx).inv (β.pos _ hx).ne') n
  exact hi.mul hi

lemma sum_panel {ι : Type} (s : Finset ι) {f : ι → Y → X B}
    (hs : ∀ l, Panel O B n (f l)) : Panel O B n (fun y => ∑ l ∈ s, f l y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact constant_panel O B (f := 0) (fun _ _ => contDiffAt_const) _
  | @insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    exact (hs l).add ih

lemma frame_panel (hs : ∀ l, Panel O B n (fun y => A₀ y (axis l)))
    (hv : ContDiffOn ℝ ∞ ξ₀ (O : Set Y)) : Panel O B n (fun y => A₀ y (ξ₀ y)) := by
  apply Panel.congr (sum_panel Finset.univ (f := fun l y => ξ₀ y l • A₀ y (axis l))
    (fun l => (hs l).smul ((EuclideanSpace.proj l : E k →L[ℝ] ℝ).contDiff.comp_contDiffOn hv)))
  exact fun _ _ => cols _ _

def active (β : Weight B) (U : Family N) (c : Line) (h : ℝ) (P : System B k) :=
  ∃ (I : Set ℝ) (T : Frame B k) (D : MatrixR k) (a s : ℝ),
    AtSystem β U c h (ref B U h) (RankOne.err B U h) I T D a s P

structure BandOn (β : Weight B) (U : Family N) (c : Line) (ε : ℝ)
    (O : Opens Y) (α : Y → ℝ) (H : Y → System B k) : Prop where
  reg : Interval B U ε
  clock : ContDiffOn ℝ ∞ α (O : Set Y)
  times : MapsTo α (O : Set Y) (Ioo 0 ε)
  data : ∀ y ∈ O, active β U c (α y) (H y)
  frame : ContDiffOn ℝ ∞ (fun y => (H y).frame) (O : Set Y)
  block : ContDiffOn ℝ ∞ (fun y => (H y).block) (O : Set Y)


end Corner.Cluster
