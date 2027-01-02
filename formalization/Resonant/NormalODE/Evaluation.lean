module
public import Resonant.NormalODE.Read

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


open Tangential.LineForm Energy
variable {W : Weight} {a : X → graph W}

lemma diff_pair {A : ℝ → Y →L[ℝ] ℝ} {g : X → Y} (hA : ContinuousAt A t)
    (hg : DifferentiableAt ℝ g x) (ht : DifferentiableAt ℝ (fun s => A s (g x)) t) :
    DifferentiableAt ℝ (fun z : X × ℝ => A z.2 (g z.1)) (x,t) := by
  let P := fun z : X × ℝ => (g z.1-g x,z.2)
  have hP : DifferentiableAt ℝ P (x,t) :=
    ((hg.comp (x,t) differentiableAt_fst).sub_const _).prodMk differentiableAt_snd
  have hd : DifferentiableAt ℝ (fun q : Y × ℝ => A q.2 q.1) (P (x,t)) := by
    rw [show P (x,t) = (0,t) by simp [P]]
    exact hA.hasFDerivAt_clm_apply_zero.differentiableAt
  refine ((hd.comp (x,t) hP).add (ht.comp (x,t) differentiableAt_snd)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun z => by simp [P]

lemma read_diff (ha : SmoothOn O a) (hx : x ∈ O)
    (ht : DifferentiableAt ℝ (read a x) t) :
    DifferentiableAt ℝ (Function.uncurry (read a)) (x,t) :=
  diff_pair (A := value W) (value_cont W).continuousAt
    ((ha x hx).differentiableAt (by simp)) ht

lemma read_deriv (ha : SmoothOn O a) (hx : x ∈ O)
    (ht : DifferentiableAt ℝ (read a x) t) (e : X) (s : ℝ) :
    fderiv ℝ (Function.uncurry (read a)) (x,t) (e,s) =
      read (df a e) x t + s*deriv (read a x) t := by
  have hd := (read_diff ha hx ht).hasFDerivAt
  have h₁ : HasFDerivAt (fun y : X => (y,t)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const t _)
  have h₂ : HasFDerivAt (fun s => (x,s)) (ContinuousLinearMap.inr ℝ X ℝ) t :=
    (hasFDerivAt_const x _).prodMk (hasFDerivAt_id _)
  have hv : fderiv ℝ (Function.uncurry (read a)) (x,t) (0,1) = deriv (read a x) t :=
    (DFunLike.congr_fun (hd.comp t h₂).fderiv (1:ℝ)).symm
  have hcomp := hd.comp x h₁
  have hh : fderiv ℝ (Function.uncurry (read a)) (x,t) (e,0) = pd (read a) e x t :=
    (DFunLike.congr_fun hcomp.fderiv e).symm
  rw [show (e,s) = (e,0) + s • ((0:X),(1:ℝ)) by simp,map_add,map_smul,hh,hv,
    ha.partial hx,smul_eq_mul]

end Corner.NormalODE
