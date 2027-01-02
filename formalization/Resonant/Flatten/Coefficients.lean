module
public import Resonant.Flatten.Glue

/-! From bilinear fields to actual coordinate matrices. Uniform
ellipticity is obtained on a small patch by closeness to the identity. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
open TauCeti.PDE Physical

def asMatrix (T : Form N) : Mat N :=
  Matrix.of fun i j => T (standard i) (standard j)

lemma op_matrix (T : Form N) : matrixBilinearForm (asMatrix T) = T := by
  ext v w
  rw [matrixBilinearForm_apply, dotProduct]
  have hi (i : Fin N) : ((asMatrix T).mulVec w) i = T (standard i) w := by
    have hh := congrArg (T (standard i)) (vector_sum w)
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    simpa only [Matrix.mulVec,dotProduct,asMatrix,Matrix.of_apply,mul_comm] using hh
  simp only [hi]
  have h := congrArg (fun x => T x w) (vector_sum v)
  simpa only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] using h

def euclid (N : ℕ) : Form N := innerSL ℝ

lemma near_bounds (T : Form N) (ht : ‖T - euclid N‖ ≤ 1/2) :
    (∀ v, (1/2) * ‖v‖^2 ≤ T v v) ∧ (∀ v w, |T v w| ≤ 2 * ‖v‖ * ‖w‖) := by
  have h₁ (v w) : |T v w - ⟪v,w⟫| ≤ 1/2 * ‖v‖ * ‖w‖ :=
    ((T - euclid N).le_opNorm₂ v w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) (norm_nonneg _))
  constructor
  · intro v
    have h := (abs_le.mp (h₁ v v)).1
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith
  · intro v w
    have h₂ := abs_real_inner_le_norm v w
    rw [abs_le] at h₂ ⊢
    constructor <;> nlinarith [(abs_le.mp (h₁ v w)).1,(abs_le.mp (h₁ v w)).2,
      mul_nonneg (norm_nonneg v) (norm_nonneg w)]

lemma lip_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E N → X}
    (hf : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 f x) :
    ∃ K, LipschitzOnWith K f (ball 0 r) := by
  have hl : LocallyLipschitzOn (closedBall 0 r) f := by
    intro x hx
    obtain ⟨K,S,hs,hK⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨K,S,mem_nhdsWithin_of_mem_nhds hs,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  exact ⟨K,hK.mono ball_subset_closedBall⟩

lemma bounds_of_lip {T : E N → Form N} {V : Field N} {K L : ℝ≥0}
    (ht : LipschitzOnWith K T (ball 0 r)) (hv : LipschitzOnWith L V (ball 0 r))
    (he : ∀ x ∈ ball 0 r, (∀ v, 1/2 * ‖v‖^2 ≤ T x v v) ∧
      (∀ v w, |T x v w| ≤ 2 * ‖v‖ * ‖w‖)) :
    Elliptic.Bounds (B N r) (fun x => asMatrix (T x)) V := by
  have hop : (fun x => matrixBilinearForm (asMatrix (T x))) = T := funext fun x => op_matrix _
  let : PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin N → Fin N → ℝ))
  have hm := continuousOn_of_continuousOn_matrixBilinearForm (a := fun x => asMatrix (T x))
    (s := ball 0 r) (by rw [hop]; exact ht.continuousOn)
  refine ⟨⟨1/2,2,?_⟩,hm.aestronglyMeasurable isOpen_ball.measurableSet,
    hv.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet,?_,⟨K,by rw [hop]; exact ht⟩⟩
  · rw [uniformlyEllipticOn_iff]
    refine ⟨by norm_num,by norm_num,fun x hx => ⟨fun v => ?_,fun v w => ?_⟩⟩
    · rw [← matrixBilinearForm_self,op_matrix]
      exact (he x hx).1 v
    · rw [← matrixBilinearForm_apply,op_matrix]
      exact (he x hx).2 v w
  · obtain ⟨G,hG,hEq⟩ := hv.extend_real
    obtain ⟨C,hC⟩ := (hG.isBounded_image (s := ball 0 r) isBounded_ball).exists_norm_le
    exact ⟨C,fun x hx => by rw [hEq hx]; exact hC _ (mem_image_of_mem _ hx)⟩

def twistLin (e : E N) : Form N →ₗ[ℝ] Form N :=
    { toFun := fun T : Form N => T.bilinearComp (R e).toContinuousLinearEquiv.toContinuousLinearMap
        (R e).toContinuousLinearEquiv.toContinuousLinearMap
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }

def twist (e : E N) : Form N →L[ℝ] Form N :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ) (E := Form N) (F := Form N) (twistLin e) 1 (fun T => by
    rw [one_mul]
    refine ((twistLin e) T).opNorm_le_bound₂ (norm_nonneg T) ?_
    intro v w
    change ‖T (R e v) (R e w)‖ ≤ _
    simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm₂ (R e v) (R e w))

lemma twist_apply (e : E N) (T : Form N) (v w : E N) :
    twist e T v w = T (R e v) (R e w) := rfl

def reflected (e : E N) (T : E N → Form N) :=
  paste e T (fun x => twist e (T (R e x)))

def field (e : E N) (T : E N → Form N) : Elliptic.Coeff N := fun x => asMatrix (reflected e T x)

lemma op_field (e : E N) (T : E N → Form N) : op (field e T) = reflected e T :=
  funext fun _ => op_matrix _

end Corner.Flatten
