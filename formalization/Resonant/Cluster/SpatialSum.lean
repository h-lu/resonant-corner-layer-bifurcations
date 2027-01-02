module
public import Resonant.Cluster.Recovery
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
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ : ℝ} {κ : Type} {π : κ → ι} {R' : Regime κ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {j : ℕ} {f₀ g₀ : ι → Y → X B} {V₀ : ι → Y → E k} {A₀ : ι → Y → Frame B k}

lemma scalar_cost {a : ι → ℝ} (ha : Cost R flat a) (hw : Cost R false W) :
    Cost R flat (fun i => a i • W i) :=
  Cost.of_le (Rate.prod hw ha (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun i => (norm_smul (a i) (W i)).le.trans_eq (mul_comm _ _))

lemma jet_scalar {a : ι → ℝ} (ha : Cost R flat a) (hw : Jets R false j W) :
    Jets R flat j (fun i => a i • W i) := by
  induction j generalizing W with
  | zero =>
    exact scalar_cost ha hw.value
  | succ j ih =>
    obtain ⟨h,p,hp,hq⟩ := hw
    exact ⟨scalar_cost ha h,
      fun l i => a i • p l i,hp.mono fun i hi => hi.smul (a i),fun l => ih (hq l)⟩

lemma field_scalar {a : ι → Y → ℝ} (ha : Path R θ flat n a) (hf : Fields R θ false n j f₀) :
    Fields R θ flat n j (fun i y => a i y • f₀ i y) :=
  ha.bilin hf (ContinuousLinearMap.lsmul ℝ ℝ) fun h₁ h₂ => jet_scalar h₁ h₂

lemma field_sum {α : Type} (s : Finset α) {u : α → ι → Y → X B}
    (hu : ∀ a, Fields R θ flat n j (u a)) :
    Fields R θ flat n j (fun i y => ∑ a ∈ s, u a i y) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Run.fixed (zero_jets B R flat j)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i).add ih

lemma field_frame (hf : ∀ l, Fields R θ false n j (fun i y => A₀ i y (axis l)))
    (hv : Path R θ flat n V₀) :
    Fields R θ flat n j (fun i y => A₀ i y (V₀ i y)) := by
  apply Run.congr (field_sum Finset.univ (u := fun l i y => V₀ i y l • A₀ i y (axis l))
    fun l => field_scalar (hv.clm (EuclideanSpace.proj l)) (hf l))
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => cols _ _

lemma field_left (hf : Fields R θ flat n j f₀) (hg : Fields R θ false n j g₀) :
    Fields R θ flat n j (fun i y => g₀ i y * f₀ i y) := by
  simp only [mul_comm (g₀ _ _)]
  exact hf.timesField hg

lemma density_fields (β : Weight B) (R : Regime ι) (θ : ι → Y) (n j : ℕ) :
    Fields R θ false n j (fun _ _ => β.density) := by
  have hi : Fields R θ false n j (fun _ _ => β.inv) :=
    Run.smooth R θ B n j (φ := fun x => (β.field x)⁻¹)
      fun x hx => (β.smooth _ hx).inv (β.pos _ hx).ne'
  exact hi.timesField hi

lemma square_fields (β : Weight B) (R : Regime ι) (θ : ι → Y) (n j : ℕ) :
    Fields R θ false n j (fun _ _ => β.square) := by
  have hi := Run.smooth R θ B n j β.smooth
  exact hi.timesField hi


end Corner.Cluster
