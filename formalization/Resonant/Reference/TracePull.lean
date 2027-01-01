module
public import Resonant.Reference.TraceCov
public import Resonant.Reference.Preliminary

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}
open NormalODE Outside Physical
variable {T : Collar d} {v : Normal} {W : Coeff N} {D : Set (E N)}
    {f g : Family N} {χ : Line} {P Q : E N × ℝ → Line} {p q : ℤ} {c : ℝ}

lemma joint_partial (hf : DifferentiableAt ℝ (joint f) (h,x)) (a : ℝ) (e : E N) :
    fderiv ℝ (joint f) (h,x) (a*h,e) =
      a * actD none f h x + ∑ i : Fin N, e i * actD (some i) f h x := by
  have ht : fderiv ℝ (joint f) (h,x) (1,0) = deriv (fun t => f t x) h :=
    (hf.hasFDerivAt.comp_hasDerivAt h
      ((hasDerivAt_id' h).prodMk (hasDerivAt_const h x))).deriv.symm
  have hx : fderiv ℝ (joint f) (h,x) (0,e) = fderiv ℝ (f h) x e :=
    (DFunLike.congr_fun (hf.hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) h x).prodMk (hasFDerivAt_id x))).fderiv e).symm
  rw [show (a*h,e) = (a*h) • ((1:ℝ),(0:E N)) + (0,e) by simp,
    map_add,map_smul,ht,hx,smul_eq_mul,mul_assoc]
  congr 1
  conv_lhs => arg 2; rw [← decompose e]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

def position (d : Data N) (z : Coord N) := d.atR z.2.1 z.2.2
def place (d : Data N) (m : Mode) (z : Coord N) := (z.1,position d (slowVar m z))
def observe (d : Data N) (m : Mode) (f : Family N) := joint f ∘ place d m

lemma position_reg (hd : Geometry d) (hz : z ∈ blockSet d) :
    ContDiffAt ℝ ∞ (position d) z :=
  (atR_smooth hd hz.2.1 z.2.2).comp (f := Prod.snd) z contDiffAt_snd

lemma place_reg (hd : Geometry d) (hy : y ∈ d.surface) (h s : ℝ) (m : Mode) :
    ContDiffAt ℝ ∞ (place d m) (h,y,s) :=
  contDiffAt_fst.prodMk ((atR_smooth hd hy (distVar m h s)).comp
    (f := Prod.snd ∘ slowVar m) (h,y,s) (slowVar_smooth _ _).snd)

def moved (d : Data N) (m : Mode) (o : Letter N) (z : Coord N) :=
  fderiv ℝ (position d) z (slowVec m o z)
def scales : Letter N → ℝ
  | .scale => 1
  | _ => 0

lemma moved_reg (hd : Geometry d) (m : Mode) (o : Letter N) (i : Fin N) :
    CoefReg d (fun z => moved d m o z i) := by
  intro z hz
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z
    (((position_reg hd hz).fderiv_right (m := ∞) (by simp)).clm_apply (slowVec_smooth _ _ _))

lemma place_diff (hp : DifferentiableAt ℝ (position d) (slowVar m z)) (o : Letter N) :
    fderiv ℝ (place d m) z (vector m o z) =
      (scales o*z.1, moved d m o (slowVar m z)) := by
  have ht := hp.hasFDerivAt.comp z ((slowVar_smooth m z).differentiableAt (by simp)).hasFDerivAt
  have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk ht
  rw [show fderiv ℝ (place d m) z = _ from hh.fderiv,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply,slowVar_diff]
  cases o <;> cases m <;> simp [vector,scales,moved]

lemma observe_smooth (hd : Geometry d) (hy : y ∈ d.surface)
    (hf : ContDiffAt ℝ ∞ (joint f) (place d m (h,y,s))) :
    ContDiffAt ℝ ∞ (observe d m f) (h,y,s) :=
  hf.comp _ (place_reg hd hy _ _ _)

end Corner.RefBuild
