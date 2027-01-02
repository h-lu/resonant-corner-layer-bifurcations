module
public import Resonant.Cluster.AmbientReal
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
open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ P Q₀ : ℝ} {e₀ : ι → ℝ → Fin k → Field N} {Z₀ : ι → ℝ → ComplexAmp k → E N → ℂ}
    {Y₀ : ι → ChartData B k}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {v₀ : ι → E N}
    {f₀ : ι → Y → X B} {g₀ : ι → Y × E N → ℝ}
    {A₀ : ChartData B k} {ζ₀ : ComplexAmp k} {b₀ : ℝ}
variable (C : Controlled β U c R τ S₀ mode δ T₀ D₀ d L L₀ Y₀)
include C

namespace Controlled

lemma frame_bounds (n : ℕ) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ i in R.l, ∀ y ∈ B.d.closed, ∀ l : Fin k,
      ‖iteratedFDeriv ℝ n (fun p : ℝ × E N => (Y₀ i).basis p.1 l p.2) (τ i,y)‖ ≤
        a * R.h i ^ (-a) := by
  have hy : ∀ᶠ i in (RankOne.across R (fun _ => B.d.closed)).l, i.2 ∈ B.d.closed :=
    RankOne.over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)
  have hh := eventually_all.mpr fun l : Fin k =>
    path_poly ((C.across _).column_path hy l n)
  filter_upwards [hh] with a ha
  exact RankOne.over_iff.mp (eventually_all.mpr ha)

lemma real_bounds (hx : ∀ᶠ i in R.l, ‖ξ₀ i‖ ≤ R.h i ^ L) (n : ℕ) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ i in R.l,
      ChartBound B.d (Y₀ i).chart n (τ i) (ξ₀ i) (a * R.h i ^ (-a)) := by
  let S := fun _ : ι => B.d.closed
  have hx' := (RankOne.range_fst R S).eventually hx
  have hy : ∀ᶠ i in (RankOne.across R S).l, i.2 ∈ B.d.closed :=
    RankOne.over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)
  have hz := path_poly ((C.across S).real_spatial (ξ₀ := ξ₀ ∘ Prod.fst) hx' hy n)
  filter_upwards [path_poly (C.real_output hx n),hz,C.frame_bounds n] with a hg hz' he
  filter_upwards [hg,RankOne.over_iff.mp hz',he] with i hi hj hk
  exact ⟨hi,fun y hh => ⟨hj y hh,hk y hh⟩⟩

lemma complex_bounds (hz : ∀ᶠ i in R.l, ‖ζ i‖ ≤ 2 * R.h i ^ L) (n : ℕ) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ i in R.l,
      ‖iteratedFDeriv ℝ n (Function.uncurry (Y₀ i).graphC.G) (τ i,ζ i)‖ ≤ a * R.h i ^ (-a) ∧
      ∀ y ∈ B.d.closed, ‖iteratedFDeriv ℝ n (spatialC (Y₀ i)) ((τ i,ζ i),y)‖ ≤ a * R.h i ^ (-a) := by
  let S := fun _ : ι => B.d.closed
  have hz' := (RankOne.range_fst R S).eventually hz
  have hy : ∀ᶠ i in (RankOne.across R S).l, i.2 ∈ B.d.closed :=
    RankOne.over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)
  have hp := path_poly ((C.across S).complex_spatial (ζ := ζ ∘ Prod.fst) hz' hy n)
  filter_upwards [path_poly (C.complex_output hz n),hp] with a hg hh
  exact hg.and (RankOne.over_iff.mp hh)
end Controlled


end Corner.Cluster
