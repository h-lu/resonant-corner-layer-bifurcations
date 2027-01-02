module
public import Resonant.Diameter.Area
public import Resonant.Reference.Intrinsic
public import Corner.Comparison
public import TauCeti.Analysis.InnerProductSpace.NormDet

@[expose] public noncomputable section
namespace Corner.Tube
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N n : ℕ} {d : Data N} {x y z u e : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {I : Set ℝ} {ξ η : E n} {A : E n →ₗ[ℝ] E N}
  {Φ : E n → E N} {v : Model n}

/-- Append the normal column before the tangential columns. -/
def append (e : E N) (A : E n →ₗ[ℝ] E N) : Model n →ₗ[ℝ] E N :=
  ((LinearMap.toSpanSingleton ℝ (E N) e).coprod A).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × E n)).toLinearMap

lemma append_apply (e : E N) (A : E n →ₗ[ℝ] E N) (v : Model n) :
    append e A v = v.fst • e + A v.snd := rfl

def shift (B : E N →ₗ[ℝ] E N) (t : ℝ) := LinearMap.id + t • B

lemma shift_norm (hn : Module.finrank ℝ (Model n) = Module.finrank ℝ (E N))
    (he : ‖e‖ = 1) (ha : ∀ w, ⟪e,A w⟫ = 0)
    (B : E N →ₗ[ℝ] E N) (hb : ∀ w, ⟪e,B w⟫ = 0) (t : ℝ) :
    (append e ((shift B t).comp A)).normDet = |(shift B t).det| * A.normDet := by
  let L := (innerSL ℝ e).toLinearMap
  let P := LinearMap.transvection L (-(t • B e))
  have inz (x : E N) : L x = ⟪e,x⟫ := rfl
  have hP : P.det = 1 := by
    unfold P
    rw [LinearMap.transvection.det,inz,inner_neg_right,
      real_inner_smul_right,hb,mul_zero,neg_zero,add_zero]
  have h : append e ((shift B t).comp A) = P.comp ((shift B t).comp (append e A)) := by
    apply LinearMap.ext
    intro w
    change _ = LinearMap.transvection L _ _
    rw [LinearMap.transvection.apply,inz,LinearMap.comp_apply,append_apply,append_apply,
      LinearMap.comp_apply]
    simp only [shift,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
      inner_add_right,real_inner_smul_right,hb,ha,real_inner_self_eq_norm_sq,he,one_pow,
      mul_one,mul_zero,add_zero,map_add,map_smul,smul_neg,smul_add]
    abel
  rw [h,LinearMap.normDet_comp_of_finrank_eq _ _ hn,LinearMap.normDet_eq_abs_det,hP,
    abs_one,one_mul,LinearMap.normDet_comp_of_finrank_eq _ _ hn,LinearMap.normDet_eq_abs_det]
  exact congrArg _ (LinearMap.normDet_toSpanSingleton_coprod he ha)


end Corner.Tube
