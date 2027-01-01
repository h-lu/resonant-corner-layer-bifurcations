module
public import Resonant.Cluster.Initial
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
lemma eventually_choose {Y Z W : Type} [Nonempty Y] [Nonempty Z] [Nonempty W]
    {P : ι → Y → Z → W → Prop} {f : Filter ι}
    (hp : ∀ᶠ i in f, ∃ y z w, P i y z w) :
    ∃ (y : ι → Y) (z : ι → Z) (w : ι → W), ∀ᶠ i in f, P i (y i) (z i) (w i) := by
  have he (i : ι) : ∃ y z w, (∃ a b c, P i a b c) → P i y z w := by
    by_cases h : ∃ a b c, P i a b c
    · obtain ⟨a,b,c,hh⟩ := h
      exact ⟨_,_,_,fun _ => hh⟩
    exact ⟨Classical.arbitrary _,Classical.arbitrary _,Classical.arbitrary _,fun hh => (h hh).elim⟩
  choose y z w hy using he
  exact ⟨y,z,w,hp.mono hy⟩

def radius (R : Regime ι) (L : ℝ) := fun i => R.h i ^ L
def halfRadius (R : Regime ι) (L : ℝ) := fun i => R.h i ^ L / 2

lemma loss_half (R : Regime ι) (L : ℝ) :
    Cost R false (fun i => (halfRadius R L i)⁻¹) := by
  apply ((Cost.const R (2:ℝ)).mul (inv_power R L)).congr
  filter_upwards with i
  rw [halfRadius,inv_div,div_eq_mul_inv]

structure Seeds (β : Weight B) (U : Family N) (R : Regime ι) (F : ι → Frame B k)
    (M : ι → MatrixR k) (l : ι → Levels k) (L : ℝ) : Prop where
  init : ∀ᶠ i in R.l, Initial β (R.h i) (base B U R i) (F i) (M i) (l i) (radius R L i)
  centers : Centers β R R.h (base B U R) F M l (halfRadius R L)

lemma Setting.positive (E : Setting β U c) (R : Regime ι) :
    ∀ᶠ i in R.l, 0 < c (R.h i) :=
  (R.down.eventually E.weight.2.2.1).mono fun _ h => h.1

lemma Setting.seeds (E : Setting β U c) (hh : ∀ᶠ i in R.l, Central β U c (R.h i)
    (radius R L i) k) : ∃ F : ι → Frame B k, ∃ M l, Seeds β U R F M l L := by
  have hi : ∀ᶠ i in R.l, ∃ T : Frame B k, ∃ D l,
      Initial β (R.h i) (base B U R i) T D l (radius R L i) := by
    filter_upwards [hh,E.regular R,E.positive R,R.pos] with i h ht hc hp
    exact h.initial ht hc (Real.rpow_pos_of_pos hp L)
  obtain ⟨F,M,l,he⟩ := eventually_choose hi
  refine ⟨F,M,l,he,he.mono fun _ h => h.center,E.scale R,fun j => ?_,loss_half R L⟩
  exact Cost.of_le (Rate.power R L) (he.mono fun i h => by
    rw [Real.norm_eq_abs]
    exact (h.bound j).trans (div_le_self h.gap.margin.le (by norm_num)))

lemma Setting.fixed (E : Setting β U c) {I : ι → Set ℝ} (hr : 0 < r)
    (hh : ∀ᶠ i in R.l, Static β U c (R.h i) (radius R L i) r (I i) k) :
    ∃ F : ι → Frame B k, ∃ M l, Centers β R R.h (base B U R) F M l (radius R L) ∧
      ∀ᶠ i in R.l, Selected β U (R.h i) (base B U R i) (I i) (F i) (M i) (radius R L i) := by
  have hi : ∀ᶠ i in R.l, ∃ T : Frame B k, ∃ D l,
      Center β (R.h i) (base B U R i) T D l (radius R L i) ∧ (∀ j, |l j| ≤ r) ∧
      Selected β U (R.h i) (base B U R i) (I i) T D (radius R L i) := by
    filter_upwards [hh,E.regular R,E.positive R,R.pos] with i h ht hc hp
    exact h.initial ht hc (Real.rpow_pos_of_pos hp L)
  obtain ⟨F,M,l,he⟩ := eventually_choose hi
  refine ⟨F,M,l,⟨he.mono fun _ h => h.1,E.scale R,fun j => ?_,inv_power R L⟩,
    he.mono fun _ h => h.2.2⟩
  exact Cost.of_le (Rate.const R hr.le) (he.mono fun _ h => h.2.1 j)


end Corner.Cluster
