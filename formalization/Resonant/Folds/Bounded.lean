module
public import Resonant.Folds.Separate

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


def box (R : ℝ) (z : X B) := {p : Y B | root z p ∧ p.1 ∈ Icc R⁻¹ R ∧ ‖p.2.1‖ ≤ R}

def normal (v : X B) := ‖v‖⁻¹ • v
def scale (v : X B) := (Real.sqrt (pair B v v))⁻¹ • v

lemma normal_one (hv : v ≠ 0) : ‖normal v‖ = 1 := by
  rw [normal,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma scale_normal (hv : pair B v v = 1) : scale (normal v) = v := by
  have hn : v ≠ 0 := by intro h; simp [h] at hv
  rw [scale,normal,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,hv,mul_one,
    ← sq,Real.sqrt_sq (by positivity),inv_inv,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

lemma scale_cont (hv : v ≠ 0) : ContinuousAt scale v := by
  have hp := pair_pos hv
  have hc : Continuous (fun u : X B => pair B u u) := by fun_prop
  exact (hc.continuousAt.sqrt.inv₀ (Real.sqrt_pos.mpr hp).ne').smul continuousAt_id

def packed (p : Y B) : Y B := (p.1,p.1 • p.2.1,p.1 • normal p.2.2)

def unpack (p : Y B) : Y B := (p.1,p.1⁻¹ • p.2.1,scale (p.1⁻¹ • p.2.2))

lemma unpack_cont (hp : 0 < p.1) (hn : ‖p.1⁻¹ • p.2.2‖ = 1) :
    ContinuousAt unpack p := by
  have h : p.1⁻¹ • p.2.2 ≠ 0 := by
    intro h
    simp [h] at hn
  have hc : ContinuousAt (fun y : Y B => y.1⁻¹) p := continuousAt_fst.inv₀ hp.ne'
  exact continuousAt_fst.prodMk_nhds ((hc.smul continuousAt_snd.fst).prodMk_nhds
    ((scale_cont h).comp (f := fun y : Y B => y.1⁻¹ • y.2.2) (hc.smul continuousAt_snd.snd)))

lemma unpack_packed (hp : root z p) : unpack (packed p) = p := by
  simp [unpack,packed,inv_smul_smul₀ hp.pos.ne',scale_normal hp.norm]

lemma packed_one (hp : root z p) : ‖(packed p).1⁻¹ • (packed p).2.2‖ = 1 := by
  simp [packed,inv_smul_smul₀ hp.pos.ne',normal_one hp.ne]

lemma rhs_bound {R M : ℝ} (ha : 0 < a) (ha' : a ≤ R) (hu : ‖u‖ ≤ R) (hz : ‖z‖ ≤ M) :
    ‖rhs a u z‖ ≤ R*R + (‖gap B‖+M)^2 + (R+‖mean B‖)^2 := by
  simp only [rhs,pow_two]
  apply norm_sub_le_of_le
  · apply norm_add_le_of_le
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact mul_le_mul ha' hu (norm_nonneg _) (ha.le.trans ha')
    · exact norm_mul_le_of_le (norm_add_le_of_le le_rfl hz) (norm_add_le_of_le le_rfl hz)
  · exact norm_mul_le_of_le (norm_sub_le_of_le hu le_rfl) (norm_sub_le_of_le hu le_rfl)

lemma V_bound {R : ℝ} (ha : 0 < a) (ha' : a ≤ R) (hu : ‖u‖ ≤ R) (hv : v ≠ 0) :
    ‖V a u * normal v‖ ≤ R*‖(1 : X B)‖ + 2*(R+‖mean B‖) := by
  refine (norm_mul_le _ _).trans ?_
  rw [normal_one hv,mul_one,V]
  apply norm_sub_le_of_le
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right ha' (norm_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_of_le hu le_rfl) (by norm_num)

lemma compact_packed (B : Base N) (R M : ℝ) :
    ∃ T : Set (Y B), IsCompact T ∧
      ∀ z : X B, ‖z‖ ≤ M → ∀ p ∈ box R z, packed p ∈ T := by
  let A := R*R + (‖gap B‖+M)^2 + (R+‖mean B‖)^2
  let C := R*‖(1 : X B)‖ + 2*(R+‖mean B‖)
  have hc (r : ℝ) : IsCompact (closure (S B '' closedBall 0 r)) :=
    (S_compact B).isCompact_closure_image_closedBall r
  refine ⟨_,(isCompact_Icc (a := R⁻¹) (b := R)).prod ((hc A).prod (hc C)),?_⟩
  rintro z hz p ⟨hp,ha,hu⟩
  refine ⟨ha,subset_closure ⟨rhs p.1 p.2.1 z,?_,(sub_eq_zero.mp hp.eqn).symm⟩,
    subset_closure ⟨V p.1 p.2.1 * normal p.2.2,?_,?_⟩⟩
  · simpa only [mem_closedBall,dist_zero_right] using rhs_bound hp.pos ha.2 hu hz
  · simpa only [mem_closedBall,dist_zero_right] using V_bound hp.pos ha.2 hu hp.ne
  · exact kernel_eq (show L p.1 p.2.1 (normal p.2.2) = 0 by rw [normal,map_smul,hp.ker,smul_zero])


end Corner.Folds

