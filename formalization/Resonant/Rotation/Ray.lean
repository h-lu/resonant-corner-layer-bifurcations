module
public import Resonant.Rotation.Coordinates

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

def pack (k : ℕ) (u : E k) (s : ℝ) := (small k).join u !₂[s]

@[simp] lemma pack_fst (u : E k) (s : ℝ) : (small k).fst (pack k u s) = u := by simp [pack]
@[simp] lemma pack_tau (u : E k) (s : ℝ) : tau (pack k u s) = s := by simp [last,pack]

lemma ext (hf : (small k).fst a = (small k).fst b) (ht : tau a = tau b) : a = b := by
  rw [last,last] at ht
  apply (small k).ext hf
  ext i
  fin_cases i
  exact ht

lemma split (a : E (k+1)) : pack k ((small k).fst a) (tau a) = a :=
  ext (pack_fst ..) (pack_tau ..)

lemma view (x : E (k+1+j)) :
    quotient (k+1) j x = pack k ((big k j).fst x) ‖(big k j).snd x‖ := by
  rw [← split (quotient (k+1) j x),front,height]

def ray {k j : ℕ} (e : E (j+1)) : E (k+1) →L[ℝ] E (k+1+j) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (big k j).join ((small k).fst a) (tau a • e)
      map_add' := fun u w => by
        apply (big k j).ext <;> simp [last,add_smul]
      map_smul' := fun c u => by
        apply (big k j).ext <;> simp [last,smul_smul] }

lemma ray_eq (e : E (j+1)) (a : E (k+1)) :
    ray e a = (big k j).join ((small k).fst a) (tau a • e) := rfl

@[simp] lemma ray_fst (e : E (j+1)) (a : E (k+1)) :
    (big k j).fst (ray e a) = (small k).fst a := (big k j).left .. 

@[simp] lemma ray_snd (e : E (j+1)) (a : E (k+1)) :
    (big k j).snd (ray e a) = tau a • e := (big k j).right ..

lemma section_eq (he : ‖e‖ = 1) (ha : 0 ≤ tau a) :
    quotient (k+1) j (ray e a) = a := by
  apply ext <;> simp [norm_smul,he,Real.norm_eq_abs,abs_of_nonneg ha]

lemma split_inner (a b : E (k+1)) :
    ⟪a,b⟫ = ⟪(small k).fst a,(small k).fst b⟫ + tau a*tau b := by
  rw [(small k).pairing,last,last]
  congr 1
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

lemma polar (a : E (k+1)) :
    ‖a‖^2 = ‖(small k).fst a‖^2 + (tau a)^2 := by
  rw [← real_inner_self_eq_norm_sq,split_inner,real_inner_self_eq_norm_sq,sq (tau a)]

lemma ray_norm (he : ‖e‖ = 1) (a : E (k+1)) : ‖ray e a‖ = ‖a‖ := by
  have h : ‖ray e a‖^2 = ‖a‖^2 := by
    rw [(big k j).norm_sq,ray_fst,ray_snd,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs,polar a]
  nlinarith [norm_nonneg (ray e a),norm_nonneg a]

end Corner.Rotation
