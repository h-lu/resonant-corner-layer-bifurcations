module
public import Resonant.Cluster.Complexify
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
abbrev XC (B : Base N) := C(↥B.d.closed,ℂ)
abbrev FrameC (B : Base N) (k : ℕ) := ComplexAmp k →L[ℂ] XC B
abbrev MatrixC (k : ℕ) := ComplexAmp k →L[ℂ] ComplexAmp k
abbrev OpC (B : Base N) := XC B →L[ℂ] XC B

def field (B : Base N) : RealForm (X B) (XC B) where
  re := Complex.reCLM.compLeftContinuous ℝ ↥B.d.closed
  im := Complex.imCLM.compLeftContinuous ℝ ↥B.d.closed
  up := Complex.ofRealCLM.compLeftContinuous ℝ ↥B.d.closed
  real w := by ext x; exact Complex.ofReal_re _
  imag w := by ext x; exact Complex.ofReal_im (w x)
  realI w := by
    ext x
    change (Complex.I * w x).re = -(w x).im
    simp
  imagI w := by
    ext x
    change (Complex.I * w x).im = (w x).re
    simp
  ext {_ _} hr hi := ContinuousMap.ext fun x => Complex.ext
    (DFunLike.congr_fun hr x) (DFunLike.congr_fun hi x)

def reAmp (k : ℕ) : ComplexAmp k →L[ℝ] E k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => (x i).re)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
def imAmp (k : ℕ) : ComplexAmp k →L[ℝ] E k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => (x i).im)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
def cxAmp (k : ℕ) : E k →L[ℝ] ComplexAmp k :=
  LinearMap.toContinuousLinearMap
    { toFun := realAmp
      map_add' := by intros; ext; simp [realAmp]
      map_smul' := by intros; ext; simp [realAmp,Complex.real_smul] }

def amp (k : ℕ) : RealForm (E k) (ComplexAmp k) where
  re := reAmp k
  im := imAmp k
  up := cxAmp k
  real x := by ext i; exact Complex.ofReal_re _
  imag x := by ext i; exact Complex.ofReal_im (x i)
  realI x := by
    ext i
    change (Complex.I * x i).re = -(x i).im
    simp
  imagI x := by
    ext i
    change (Complex.I * x i).im = (x i).re
    simp
  ext {_ _} hr hi := by
    ext i
    exact Complex.ext (congrArg (fun x : E k => x i) hr) (congrArg (fun x : E k => x i) hi)

lemma norm_realAmp (ξ : E k) : ‖realAmp ξ‖ = ‖ξ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq,realAmp]


end Corner.Cluster
