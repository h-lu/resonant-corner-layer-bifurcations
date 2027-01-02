module
public import Resonant.Cluster.StepPath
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
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {K : ι → Correction B k} {σ : ι → ℝ}
variable {X₀ : ι → ℝ → Step B k}
def movedFrame (F : ι → Frame B k) (X₀ : ι → ℝ → Step B k) :=
  fun i t => F i + (X₀ i t).1

def movedBlock (R : Regime ι) (M : ι → MatrixR k) (X₀ : ι → ℝ → Step B k) :=
  fun i t => ratio (R.h i) (timeH (R.h i) t) • (M i + (X₀ i t).2)

def movingSet (R : Regime ι) (L : ℝ) := fun i => middle (R.h i ^ L)

lemma Seeds.valid (C : Seeds β U R F M l L) (E : Setting β U c)
    (hd : Admissible β R (start β U R F M l) d) :
    let X₀ := correction β U R F (start β U R F M l) d
    ∀ᶠ i in (narrow R).l, Valid β U (movingSet R L i.1) true (R.h i.1) (halfRadius R L i.1)
      (movedFrame F X₀ i.1) (movedBlock R M X₀ i.1) i.2 := by
  have hx := C.small E hd
  have hh := E.select (R := narrow R) (F := fun i => F i.1) (M := fun i => M i.1)
    (l := fun i => l i.1) (L := L) (narrow_var R) ((shrink_fst R).eventually C.init)
    (C.rotation E hd) (cost_fst hx) (cost_snd hx)
  exact hh

lemma Setting.moving_windows (E : Setting β U c)
    (hh : ∀ᶠ i in R.l, Central β U c (R.h i) (radius R L i) k) :
    Windows β U R (movingSet R L) true k := by
  obtain ⟨F,M,l,C⟩ := E.seeds hh
  obtain ⟨d,hd⟩ := C.admissible.exists
  let X₀ := correction β U R F (start β U R F M l) d
  have ht := window_near (R := R) (P := fun i t => Valid β U (movingSet R L i)
    true (R.h i) (halfRadius R L i) (movedFrame F X₀ i) (movedBlock R M X₀ i) t)
    (C.valid E hd)
  refine ⟨halfRadius R L,movedFrame F X₀,movedBlock R M X₀,?_⟩
  filter_upwards [ht,C.paths E hd,eventually_gt_atTop (0:ℝ)] with p hi hx hp
  have hτ := boxes_small R hp
  refine ⟨hτ,hi,fun n => ?_,fun n => ?_,boxed (loss_half R L) p⟩
  · exact (Run.fixed (boxed C.centers.frame p)).add (step_fst (hx n))
  · exact ((Run.fixed (boxed C.centers.block p)).add (step_snd (hx n))).smul
      (ratio_path hτ n)


end Corner.Cluster
