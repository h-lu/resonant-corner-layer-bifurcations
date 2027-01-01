module
public import Corner.Normal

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



def Reg (O : Set X) (F : X → Line) :=
  ∀ x ∈ O, ∀ s, ContDiffAt ℝ ∞ (Function.uncurry F) (x,s)
def pd (F : X → Line) (e : X) := fun x s => fderiv ℝ (fun y => F y s) x e
def rd (F : X → Line) (j : ℕ) := fun x => iteratedDeriv j (F x)

lemma Reg.slice (h : Reg O F) (hx : x ∈ O) : ContDiff ℝ ∞ (F x) :=
  contDiff_iff_contDiffAt.mpr fun s => (h x hx s).comp (f := fun t => (x,t)) s
    (contDiffAt_const.prodMk contDiffAt_id)

lemma Reg.at_s (h : Reg O F) (hx : x ∈ O) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun y => F y s) x := (h x hx s).comp (f := fun y => (y,s)) x
  (contDiffAt_id.prodMk contDiffAt_const)

lemma Reg.dir (h : Reg O F) (e : X) : Reg O (pd F e) := by
  intro x hx s
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun z : X × ℝ => fun y => F y z.2))
      ((x,s),x) := (h x hx s).comp (f := fun z : (X × ℝ) × X => (z.2,z.1.2)) ((x,s),x)
    (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact (hh.fderiv (g := Prod.fst) (m := ∞) contDiffAt_fst (by simp)).clm_apply contDiffAt_const

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma rd_zero (F : X → Line) : rd F 0 = F := by ext; simp [rd]
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma rd_succ (F : X → Line) (j : ℕ) : rd F (j+1) = fun x => deriv (rd F j x) := by
  ext; simp [rd,iteratedDeriv_succ]

lemma Reg.line (h : Reg O F) (j : ℕ) : Reg O (rd F j) := by
  induction j with
  | zero => rwa [rd_zero]
  | succ j ih =>
    rw [rd_succ]
    intro x hx s
    have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun z : X × ℝ => rd F j z.1))
        ((x,s),s) := (ih x hx s).comp (f := fun z : (X × ℝ) × ℝ => (z.1.1,z.2)) ((x,s),s)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (hh.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

lemma Reg.add (h : Reg O F) (g : Reg O G) : Reg O (F+G) :=
  fun _ hx t => (h _ hx t).add (g _ hx t)
lemma Reg.sub (h : Reg O F) (g : Reg O G) : Reg O (F-G) :=
  fun _ hx t => (h _ hx t).sub (g _ hx t)
lemma Reg.mul (h : Reg O F) (g : Reg O G) : Reg O (F*G) :=
  fun _ hx t => (h _ hx t).mul (g _ hx t)

lemma horizontal (h : Reg O F) (hx : x ∈ O) (s : ℝ) (e : X) :
    fderiv ℝ (Function.uncurry F) (x,s) (e,0) = pd F e x s := by
  have ht : HasFDerivAt (fun y : X => (y,s)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const s _)
  have hh := ((h x hx s).differentiableAt (by simp)).hasFDerivAt.comp x ht
  exact (DFunLike.congr_fun hh.fderiv e).symm

lemma vertical (h : Reg O F) (hx : x ∈ O) (s : ℝ) :
    fderiv ℝ (Function.uncurry F) (x,s) (0,1) = deriv (F x) s := by
  have ht : HasFDerivAt (fun t => (x,t)) (ContinuousLinearMap.inr ℝ X ℝ) s :=
    (hasFDerivAt_const x _).prodMk (hasFDerivAt_id _)
  have hh := ((h x hx s).differentiableAt (by simp)).hasFDerivAt.comp s ht
  exact (DFunLike.congr_fun hh.fderiv 1).symm


end Corner.NormalODE

