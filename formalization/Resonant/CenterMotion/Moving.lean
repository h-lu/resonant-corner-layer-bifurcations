module
public import Resonant.CenterMotion.Select
public import Resonant.Cluster.Moving

@[expose] public noncomputable section
namespace Corner.CenterMotion
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

lemma valid (C : Seeds β U R F₀ M₀ l L)
    (h₂ : ∀ᶠ i in R.l, Initial β (R.h i) (base B U R i) (F₀ i) (M₀ i) (l i) (2*radius R L i))
    (E : Setting β U c)
    (hd : Admissible β R (start β U R F₀ M₀ l) d) :
    let X₀ := Cluster.correction β U R F₀ (start β U R F₀ M₀ l) d
    ∀ᶠ i in (narrow R).l, Valid β U (around R L i.1) true (R.h i.1) (radius R L i.1)
      (movedFrame F₀ X₀ i.1) (movedBlock R M₀ X₀ i.1) i.2 := by
  have hx := C.small E hd
  have hh := select E (R := narrow R) (F₀ := fun i => F₀ i.1) (M₀ := fun i => M₀ i.1)
    (l := fun i => l i.1) (L := L) (narrow_var R) ((shrink_fst R).eventually h₂)
    (C.rotation E hd) (cost_fst hx) (cost_snd hx)
  exact hh

lemma moving (E : Setting β U c)
    (hh : ∀ᶠ i in R.l, Wide β U c (R.h i) (radius R L i) k) :
    Cluster.Windows β U R (around R L) true k := by
  obtain ⟨F₀,M₀,l,C,h₂⟩ := seeds E hh
  obtain ⟨d,hd⟩ := C.admissible.exists
  let X₀ := Cluster.correction β U R F₀ (start β U R F₀ M₀ l) d
  have ht := window_near (R := R) (P := fun i t => Valid β U (around R L i)
    true (R.h i) (radius R L i) (movedFrame F₀ X₀ i) (movedBlock R M₀ X₀ i) t)
    (valid C h₂ E hd)
  refine ⟨radius R L,movedFrame F₀ X₀,movedBlock R M₀ X₀,?_⟩
  filter_upwards [ht,C.paths E hd,eventually_gt_atTop (0:ℝ)] with p hi hx hp
  have hτ := boxes_small R hp
  refine ⟨hτ,hi,fun n => ?_,fun n => ?_,boxed (inv_power R L) p⟩
  · exact (Run.fixed (boxed C.centers.frame p)).add (step_fst (hx n))
  · exact ((Run.fixed (boxed C.centers.block p)).add (step_snd (hx n))).smul
      (ratio_path hτ n)

end Corner.CenterMotion
