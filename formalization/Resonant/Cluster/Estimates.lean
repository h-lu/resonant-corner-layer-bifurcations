module
public import Resonant.Cluster.Green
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
lemma sum_cost {Y α : Type} [NormedAddCommGroup Y] (s : Finset α)
    {f : ι → α → Y} (he : ∀ j, Cost R flat (fun i => f i j)) :
    Cost R flat (fun i => ∑ j ∈ s, f i j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Cost.zero (Y := Y) R flat
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (he i).add ih

lemma column_cost {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : ι → E k →L[ℝ] Y} (he : ∀ j, Cost R flat (fun i => L i (axis j))) :
    Cost R flat L := by
  apply RankOne.operator_cost
  intro f hf
  have hd (i : ι) : L i (f i) = ∑ j, (f i) j • L i (axis j) := by
    conv_lhs => rw [← split_axis (f i),map_sum]
    simp only [map_smul]
  simp only [hd]
  exact sum_cost _ fun j => (he j).smul (hf.clm (EuclideanSpace.proj j))

lemma rest_cost (β : Weight B) (ht : Cost R false F) (hw : Cost R flat W) :
    Cost R flat (fun i => rest β (F i) (W i)) := by
  simp only [rest_apply]
  have h₁ := ht.clm (Z := X B →L[ℝ] E k) (get β k)
  have h₂ := apply_right h₁ hw
  exact hw.sub (apply_right ht h₂)

lemma rhs_cost (β : Weight B) (hr : Cost R false (fun i => (H i ^ 2)⁻¹))
    (hw : Cost R flat W) : Cost R flat (fun i => rhs β (H i) (W i)) :=
  (hw.mul_left (Cost.const R β.density)).smul hr

lemma ordinary_cost (β : Weight B) (hw : Cost R flat (fun i => emb B (β.inv * W i))) :
    Cost R flat (fun i => emb B (W i)) :=
  Cost.of_le (Rate.prod (Rate.const R (norm_nonneg β.vec)) hw
    (Eventually.of_forall fun _ => norm_nonneg _)) (Eventually.of_forall fun _ => β.ordinary_le _)

structure Scale (R : Regime ι) (H : ι → ℝ) (V : ι → X B) : Prop where
  sq : Cost R false (fun i => H i ^ 2)
  inv : Cost R false (fun i => (H i ^ 2)⁻¹)
  pot : Cost R false (fun i => Folds.pot (H i ^ 3) (V i))

lemma Scale.translated (hs : Scale R H V) (β : Weight B) (hl : Cost R false Λ) :
    Cost R false (fun i => Folds.pot (H i ^ 3) (V i) - ((H i ^ 2)⁻¹ * Λ i) • β.density) :=
  hs.pot.sub ((Cost.const R β.density).smul (hs.inv.mul hl))

lemma Scale.mode (hs : Scale R H V) (hl : Cost R false Λ)
    (he : ∀ᶠ i in R.l, 0 < H i ∧ β.mass (W i) (W i) = 1 ∧
      Acts (H i) (V i) (W i) (β.density * (Λ i • W i))) :
    Cost R false W := by
  apply Forced.gain (hs.translated β hl) (rhs_cost β hs.inv (Cost.zero R false)) _
  · filter_upwards [he] with i hi
    rw [rhs_apply,forced_shift β hi.1,zero_add]
    exact hi.2.2
  apply ordinary_cost β
  refine Cost.of_le (Rate.const R zero_le_one) ?_
  filter_upwards [he] with i hi
  apply le_of_sq_le_sq _ zero_le_one
  rw [← β.mass_self,hi.2.1,one_pow]


end Corner.Cluster
