module
public import Resonant.NormalODE.Slope
public import Resonant.NormalODE.Perp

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
variable {W : Weight} {a b : X → graph W} {δ : ℝ}

/-- Auxiliary graph summand for repeated differentiation of a moving shift. -/
def Family (O : Set X) (W : Weight) (δ : ℝ) (p : X → ℝ)
    (F : X → Line) (a b : X → graph W) :=
  ∀ x ∈ O, Forced (a x) (δ-p x) (load F x + J W (b x))

lemma Family.equation (h : Family O W δ p F a b) (hs : Shift V W δ)
    (hf : Bound O (-1) F) (hx : x ∈ O) :
    ShiftedSolve V (F x + read b x) (read a x) (p x) := by
  have he : ⇑(load F x + J W (b x)) =ᵐ[volume] F x + read b x := by
    filter_upwards [Lp.coeFn_add (load F x) (J W (b x)),hf.ae hx,rep_ae (b x)]
      with t ht h1 h2
    rw [ht,Pi.add_apply,h1,h2,Pi.add_apply,read]
  exact ((h x hx).classical hs ((hf.reg.slice hx).continuous.add (rep_cont _)) he).1

lemma dot_deriv {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {f : ℝ → Z}
    {v : Z} (hf : HasDerivAt f v t) (u : Z) :
    HasDerivAt (fun s => ⟪f s,u⟫) ⟪v,u⟫ t := by
  simpa using! hf.inner ℝ (hasDerivAt_const t u)

lemma along_line {g : X → Y} (hg : SmoothOn O g) (hx : x ∈ O) (e : X) :
    HasDerivAt (fun r : ℝ => g (x+r • e)) (df g e x) 0 :=
  ((hg _ hx).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt e

lemma Family.dir [FiniteDimensional ℝ X] (h : Family O W δ p F a b)
    (ho : IsOpen O) (hp : SmoothOn O p) (hf : Bound O (-1) F)
    (ha : SmoothOn O a) (hb : SmoothOn O b) (e : X) :
    Family O W δ p (pd F e) (df a e) (df b e - df p e • a) := by
  intro x hx v
  have hv := along_line ha hx e
  have hb' := along_line hb hx e
  have hp' := along_line hp hx e
  have hf' : HasDerivAt (fun r : ℝ => load F (x+r • e)) (load (pd F e) x) 0 :=
    (hf.hasFDeriv ho hx).hasLineDerivAt e
  have hj := (J W).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
  have hk := (J W).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb'
  have hd := (dot_deriv hv v).sub ((hp'.const_sub δ).mul (dot_deriv hj (J W v)))
  have hd' := dot_deriv (hf'.add hk) (J W v)
  have hmem : ∀ᶠ r : ℝ in 𝓝 0, x + r • e ∈ O := by
    have ht : Continuous (fun r : ℝ => x + r • e) := by fun_prop
    exact ht.continuousAt.eventually (ho.eventually_mem (by simpa using hx))
  have he := (hd.congr_of_eventuallyEq (f₁ := fun r : ℝ =>
    ⟪load F (x+r • e) + J W (b (x+r • e)),J W v⟫)
    (hmem.mono fun r hr => (h _ hr v).symm)).unique hd'
  simp only [zero_smul,add_zero,Function.comp_apply,inner_add_left] at he
  simp only [show (df b e - df p e • a) x = df b e x - df p e x • a x from rfl,map_sub,map_smul,inner_add_left,inner_sub_left,real_inner_smul_left]
  linarith

end Corner.NormalODE
