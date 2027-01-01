module
public import Resonant.NormalODE.Jet

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {V f g u w : Line} {v : Normal} {a b c r s t δ : ℝ}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G : X → Line} {σ : ℝ} {m n : ℤ} {i j k : ℕ}



lemma flip_partial {u : X → ℝ} (hu : ContDiffAt ℝ ∞ u x) (v w : X) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
  have d := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

lemma Reg.exchange (h : Reg O F) (ho : IsOpen O) (hx : x ∈ O) (e : X) (s : ℝ) :
    pd (rd F 1) e x s = deriv (pd F e x) s := by
  let g := fun y t => fderiv ℝ (Function.uncurry F) (y,t) (0,1)
  let k := fun y t => fderiv ℝ (Function.uncurry F) (y,t) (e,0)
  have hg : Reg O g := fun y hy t => ((h _ hy t).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hk : Reg O k := fun y hy t => ((h _ hy t).fderiv_right (by simp)).clm_apply contDiffAt_const
  have h₁ : (fun y => rd F 1 y s) =ᶠ[𝓝 x] (fun y => g y s) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [g,vertical h hy,rd,iteratedDeriv_one]
  have h₂ : k x = pd F e x := funext fun t => horizontal h hx t e
  have d := (h x hx s).isSymmSndFDerivAt (by simp)
  have hd : fderiv ℝ (Function.uncurry g) (x,s) (e,0) =
      fderiv ℝ (Function.uncurry k) (x,s) (0,1) :=
    (flip_partial (h x hx s) _ _).trans ((d _ _).trans (flip_partial (h x hx s) _ _).symm)
  rw [horizontal hg hx,vertical hk hx,h₂] at hd
  exact (DFunLike.congr_fun h₁.fderiv_eq _).trans hd

lemma Reg.commute (h : Reg O F) (ho : IsOpen O) (hx : x ∈ O) (e : X) (j : ℕ) :
    pd (rd F j) e x = rd (pd F e) j x := by
  induction j with
  | zero => rw [rd_zero,rd_zero]
  | succ j ih =>
    have ht : rd (rd F j) 1 = rd F (j+1) := by rw [rd_succ _ j,rd_succ,rd_zero]
    rw [← ht,rd_succ _ j]
    exact (funext ((h.line j).exchange ho hx e)).trans (congrArg deriv ih)

lemma pd_add (h : Reg O F) (g : Reg O G) (hx : x ∈ O) (e : X) :
    pd (F+G) e x = (pd F e + pd G e) x := by
  ext t
  exact DFunLike.congr_fun ((((h.at_s hx t).differentiableAt (by simp)).hasFDerivAt.add
    ((g.at_s hx t).differentiableAt (by simp)).hasFDerivAt).fderiv) e

lemma pd_mul (h : Reg O F) (g : Reg O G) (hx : x ∈ O) (e : X) :
    pd (F*G) e x = (F*pd G e + G*pd F e) x := by
  ext t
  exact DFunLike.congr_fun ((((h.at_s hx t).differentiableAt (by simp)).hasFDerivAt.mul
    ((g.at_s hx t).differentiableAt (by simp)).hasFDerivAt).fderiv) e


end Corner.NormalODE

