module
public import Resonant.WeightRank.Volume

@[expose] public noncomputable section
namespace Corner.PathCalc
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {T X Y Z : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {n m : ℕ}

def post (hf : ContDiff ℝ ∞ f) (u : C(T,X)) : C(T,Y) :=
  ⟨fun t => f (u t),hf.continuous.comp u.continuous⟩

lemma cont (hf : ContDiff ℝ ∞ f) : Continuous (post (T := T) hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.continuous.comp continuous_eval

def act (a : C(T,X →L[ℝ] Y)) : C(T,X) →L[ℝ] C(T,Y) :=
  { toFun := fun u => ⟨fun t => a t (u t),a.continuous.clm_apply u.continuous⟩
    map_add' := fun u v => by ext; simp
    map_smul' := fun c u => by ext; simp
    cont := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (a.continuous.comp continuous_snd).clm_apply continuous_eval }

def lift (T X Y : Type) [TopologicalSpace T] [CompactSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    C(T,X →L[ℝ] Y) →L[ℝ] C(T,X) →L[ℝ] C(T,Y) := by
  let L : C(T,X →L[ℝ] Y) →ₗ[ℝ] C(T,X) →L[ℝ] C(T,Y) :=
    { toFun := act
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := C(T,X →L[ℝ] Y))
    (F := C(T,X) →L[ℝ] C(T,Y)) L 1 fun a => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun u =>
    ((L a u).norm_le (mul_nonneg (norm_nonneg a) (norm_nonneg u))).mpr fun t => ?_
  exact ((a t).le_opNorm (u t)).trans
    (mul_le_mul (a.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

lemma derivative (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (by simp)

lemma eval_bound (t : T) : ‖ContinuousMap.evalCLM ℝ (M := X) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (u.norm_coe_le_norm t).trans_eq (one_mul _).symm

end Corner.PathCalc
