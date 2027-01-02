module
public import Resonant.NormalODE.Growth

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


variable {Q : X → Line}

def Grows (O : Set X) (F : X → Line) : ℕ → Prop
  | 0 => ∀ x ∈ O, PolynomialGrowth (F x)
  | i+1 => ∀ e : X, Grows O (pd F e) i

def Moderate (O : Set X) (F : X → Line) := ∀ i, Grows O F i

lemma Moderate.dir (h : Moderate O F) (e : X) : Moderate O (pd F e) := fun i => h (i+1) e

lemma Bound.primitive (ho : IsOpen O) (hf : Reg O F) (h : Bound O m (rd F 1)) :
    Moderate O F := by
  intro i
  induction i generalizing F with
  | zero =>
    intro x hx
    refine primitive_growth ((hf.slice hx).differentiable (by simp)) ?_
    simpa [rd] using h.growth hx
  | succ i ih =>
    exact fun e => ih (hf.dir e) ((h.dir e).congr ho fun x hx => (hf.commute ho hx e 1).symm)

lemma pd_sub (h : Reg O F) (g : Reg O G) (hx : x ∈ O) (e : X) :
    pd (F-G) e x = (pd F e - pd G e) x := by
  ext t
  exact DFunLike.congr_fun ((((h.at_s hx t).differentiableAt (by simp)).hasFDerivAt.sub
    ((g.at_s hx t).differentiableAt (by simp)).hasFDerivAt).fderiv) e

lemma pd_congr (he : EqOn F G O) (ho : IsOpen O) (e : X) :
    EqOn (pd F e) (pd G e) O := by
  intro x hx
  ext s
  have h : (fun x => F x s) =ᶠ[𝓝 x] fun x => G x s :=
    (ho.eventually_mem hx).mono (fun y hy => congrFun (he hy) s)
  exact DFunLike.congr_fun h.fderiv_eq e

lemma Equation.dir (he : Equation O Q F U) (ho : IsOpen O) (hq : Reg O Q)
    (hf : Reg O F) (hu : Reg O U) (e : X) :
    Equation O Q (pd F e - pd Q e * U) (pd U e) := by
  intro x hx
  rw [← hu.commute ho hx, pd_congr he ho e hx,pd_sub (hq.mul hu) hf hx]
  simp only [Pi.sub_apply,Pi.mul_apply,pd_mul hq hu hx,Pi.add_apply]
  ring

lemma Rates.minus (h : Rates O σ m F i) (g : Rates O σ m G i) (ho : IsOpen O)
    (hf : Reg O F) (hg : Reg O G) : Rates O σ m (F-G) i := by
  let p : X → ℝ := fun _ => -1
  have hn := ((coefficient (σ := σ) (p := p) (O := O) (fun _ _ => contDiffAt_const)).rates i)
  have hp : Reg O (coeff p) := fun _ _ _ => contDiffAt_const
  have he := hn.mul g ho hp hg
  rw [zero_add] at he
  exact (h.add he ho hf (hp.mul hg)).congr ho fun x _ => by ext; simp [coeff,p,sub_eq_add_neg]

/-- Gain of one order, uniform after arbitrary parameter derivatives. -/
lemma Equation.gain (he : Equation O Q F U) (ho : IsOpen O)
    (hσ : Side σ) (hr : Rises O σ Q) (hq : Order O σ 1 Q)
    (hf : Order O σ m F) (hu : Reg O U) (hp : Moderate O U) :
    Order O σ (m-1) U := by
  refine ⟨hu,fun i => ?_⟩
  have hf' := hf.rates i
  have hs := hf.reg
  clear hf
  induction i generalizing F U with
  | zero => exact he.size hσ hr hf'.size hu (hp 0)
  | succ i ih =>
    refine ⟨he.size hσ hr hf'.size hu (hp 0),fun e => ?_⟩
    have hv := ih he hu hp hf'.down hs
    have hh := ((hq.dir e).rates i).mul hv ho (hq.reg.dir e) hu
    rw [show 1+(m-1) = m by ring] at hh
    exact ih (he.dir ho hq.reg hs hu e) (hu.dir e) (hp.dir e)
      ((hf'.2 e).minus hh ho (hs.dir e) ((hq.reg.dir e).mul hu))
      ((hs.dir e).sub ((hq.reg.dir e).mul hu))

lemma Equation.basic (he : Equation O Q F U) (ho : IsOpen O)
    (hr : ∀ σ, Side σ → Rises O σ Q) (hq : Bound O 1 Q)
    (hf : Bound O m F) (hu : Reg O U) (hp : Moderate O U) :
    Bound O (m-1) U :=
  fun σ hσ => he.gain ho hσ (hr σ hσ) (hq σ hσ) (hf σ hσ) hu hp

end Corner.NormalODE
