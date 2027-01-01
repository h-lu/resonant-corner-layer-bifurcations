module
public import Resonant.Reference.TraceCoeff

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

def args (m : Mode) (z : Coord N) := ((slowVar m z).2,lineVar m z.1 z.2.2)
def readP (m : Mode) (P : E N × ℝ → Line) := Function.uncurry P ∘ args m

def lineSpeed (m : Mode) (o : Letter N) (z : Coord N) :=
  match m,o with
  | .fast,.line => 1
  | .trace _,.scale => -(z.2.2 / z.1)
  | _,_ => 0

lemma args_reg (m : Mode) (hz : 0 < z.1) : ContDiffAt ℝ ∞ (args m) z := by
  apply (slowVar_smooth m z).snd.prodMk
  cases m with
  | fast => exact contDiffAt_snd.snd
  | trace => exact contDiffAt_snd.snd.div contDiffAt_fst hz.ne'

lemma line_diff (m : Mode) (hz : 0 < z.1) (o : Letter N) :
    fderiv ℝ (fun z : Coord N => lineVar m z.1 z.2.2) z (vector m o z) = lineSpeed m o z := by
  have hh := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := z.2)).comp z hasFDerivAt_snd
  cases m with
  | fast =>
    rw [show fderiv ℝ (fun z : Coord N => lineVar .fast z.1 z.2.2) z = _ from hs.fderiv]
    cases o <;> rfl
  | trace σ =>
    rw [show fderiv ℝ (fun z : Coord N => lineVar (.trace σ) z.1 z.2.2) z = _ from
      (hs.mul ((hasDerivAt_inv hz.ne').comp_hasFDerivAt z hh)).fderiv]
    cases o <;> simp [vector,lineSpeed,smul_apply,add_apply]; field_simp

lemma args_diff (m : Mode) (hz : 0 < z.1) (o : Letter N) :
    fderiv ℝ (args m) z (vector m o z) =
      ((slowVec m o (slowVar m z)).2,lineSpeed m o z) := by
  have hl : DifferentiableAt ℝ (fun z : Coord N => lineVar m z.1 z.2.2) z :=
    (args_reg m hz).snd.differentiableAt (by simp)
  have hm := (hasFDerivAt_snd (𝕜 := ℝ) (p := slowVar m z)).comp z
    ((slowVar_smooth m z).differentiableAt (by simp)).hasFDerivAt
  rw [show fderiv ℝ (args m) z = _ from (hm.prodMk hl.hasFDerivAt).fderiv,
    ContinuousLinearMap.prod_apply,line_diff m hz o,ContinuousLinearMap.comp_apply,slowVar_diff]
  rfl

lemma readP_reg (hd : Geometry d) (hp : Reg (chart T) P) (m : Mode) :
    TraceReg d m (readP m P) := by
  filter_upwards [small] with h hh y hy s hs
  have hx := panel_chart hd T (on_panel hy hs.1)
  exact (hp _ hx (lineVar m h s)).comp (f := args m) _ (args_reg m hh.1)

lemma step_readP (hp : Reg (chart T) P) (hz : 0 < z.1)
    (hx : (slowVar m z).2 ∈ chart T) (o : Letter N) :
    stepD m o (readP m P) z =
      pd P (slowVec m o (slowVar m z)).2 (slowVar m z).2 (lineVar m z.1 z.2.2) +
      lineSpeed m o z * readP m (rd P 1) z := by
  have hv : DifferentiableAt ℝ (Function.uncurry P) (args m z) :=
    (hp _ hx _).differentiableAt (by simp)
  rw [stepD,readP,fderiv_comp _ hv ((args_reg m hz).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,args_diff _ hz]
  set a := (slowVec m o (slowVar m z)).2
  set b := lineSpeed m o z
  rw [show (a,b) = (a,(0:ℝ)) + b • ((0:E N × ℝ),(1:ℝ)) by simp,map_add,map_smul]
  unfold args
  rw [horizontal hp hx,vertical hp hx,smul_eq_mul,rd_succ,rd_zero]
  rfl


lemma readP_near (hd : Geometry d) (T : Collar d)
    (he : ∀ z : Coord N, 0 < z.1 → (slowVar m z).2 ∈ chart T → F z = G z) :
    TraceNear d m F G := by
  filter_upwards [small] with h hh y hy s hs
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hh.1),
    (slowVar_smooth m (h,y,s)).snd.continuousAt.eventually
      ((chart_open T).eventually_mem (panel_chart hd T (on_panel hy hs.1)))] with z hz ht
  exact he z hz ht

lemma readP_base (hd : Geometry d) (hp : Reg (chart T) P) (m : Mode) (e : E N) :
    TraceNear d m (readP m (pd P (e,0))) (stepD m (.base e) (readP m P)) := by
  apply readP_near hd T
  intro z hz hx
  rw [step_readP hp hz hx]
  cases m <;> simp only [lineSpeed,slowVec,zero_mul,add_zero] <;> rfl

lemma readP_fast (hd : Geometry d) (hp : Reg (chart T) P) :
    TraceNear d .fast
      (readP .fast (coeff Prod.snd * pd P (0,1))) (stepD .fast .scale (readP .fast P)) := by
  apply readP_near hd T
  intro z hz hx
  rw [step_readP hp hz hx]
  simp only [lineSpeed,slowVec,zero_mul,add_zero]
  let r := (slowVar Mode.fast z).2.2
  rw [show ((0:E N),r) = r • ((0:E N),(1:ℝ)) by simp]
  simp only [pd,map_smul]
  rfl

lemma readP_trace (hd : Geometry d) (hp : Reg (chart T) P) (σ : ℝ) :
    TraceNear d (.trace σ)
      (fun z => -1 * readP (.trace σ) (time _ * rd P 1) z)
      (stepD (.trace σ) .scale (readP (.trace σ) P)) := by
  apply readP_near hd T
  intro z hz hx
  rw [step_readP hp hz hx]
  simp [lineSpeed,slowVec,pd,readP,args,time,lineVar]
  exact map_zero _

lemma readP_line (hd : Geometry d) (hp : Reg (chart T) P) :
    TraceNear d .fast
      (Prod.fst * readP .fast (pd P (0,1)) + readP .fast (rd P 1))
      (stepD .fast .line (readP .fast P)) := by
  apply readP_near hd T
  intro z hz hx
  rw [step_readP hp hz hx]
  simp only [lineSpeed,slowVec,one_mul,Pi.add_apply,Pi.mul_apply]
  let r := (slowVar Mode.fast z).1
  rw [show ((0:E N),r) = r • ((0:E N),(1:ℝ)) by simp]
  simp only [pd,map_smul]
  rfl

end Corner.RefBuild
