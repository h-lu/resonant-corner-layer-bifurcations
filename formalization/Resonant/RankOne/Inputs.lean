module
public import Resonant.RankOne.Sequence
public import Resonant.Scalar.Bounds
public import Resonant.Scalar.Regular

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

def params (B : Base N) (U : Family N) (i : ℕ) (H₀ δ t : ℝ) : ScalarModel.Param (X B) :=
  let h := timeH H₀ t
  ScalarModel.scaled δ (mass B U i H₀ t) (level B U i h)
    (op B U i h) (vector B U i h) (err B U h) (pair B (vector B U i h))

def spanY (B : Base N) (U : Family N) (i : ℕ) (H₀ δ t : ℝ) := mass B U i H₀ t * δ^5

def coord (B : Base N) (U : Family N) (i : ℕ) (H₀ δ t : ℝ) :=
  (ScalarModel.form (X B)).out (params B U i H₀ δ t) (δ^5) (spanY B U i H₀ δ t)

def inverseY (B : Base N) (U : Family N) (i : ℕ) (H₀ δ t : ℝ) :=
  (ScalarModel.form (X B)).back (params B U i H₀ δ t) (δ^5) (spanY B U i H₀ δ t)

def minimumG (B : Base N) (U : Family N) (i : ℕ) (H₀ δ t : ℝ) :=
  (ScalarModel.form (X B)).bottom (params B U i H₀ δ t) (spanY B U i H₀ δ t)

def realChart (B : Base N) (U : Family N) (i : ℕ) (H₀ δ : ℝ)
    (F : Family N) (W : ℝ × ℝ → Field N) :=
  chart B U i H₀ (δ^4) F W (coord B U i H₀ δ) (minimumG B U i H₀ δ) (inverseY B U i H₀ δ)

def Tested (B : Base N) (U : Family N) (i : ℕ) (H₀ δ r t : ℝ) :=
  (ScalarModel.form (X B)).Strip (params B U i H₀ δ t) (δ^5) (spanY B U i H₀ δ t)
    r (height B U i H₀ (δ^4) t)

def Regular (B : Base N) (U : Family N) (i : ℕ) (H₀ δ t : ℝ) :=
  ContDiffAt ℝ ∞ (params B U i H₀ δ) t ∧ ContDiffAt ℝ ∞ (spanY B U i H₀ δ) t

lemma Patch.regular {O : Opens ℝ} (hp : Patch B U i O a b ε)
    (ht : timeH H₀ t ∈ O) (hd : 0 < δ) : Regular B U i H₀ δ t := by
  have hx := (time_smooth H₀).contDiffAt (x := t)
  have hv : ContDiffAt ℝ ∞ (fun z => vector B U i (timeH H₀ z)) t :=
    (hp.smooth ht).2.comp t hx
  have hm : ContDiffAt ℝ ∞ (mass B U i H₀) t :=
    (moment_smooth B).contDiffAt.of_le (show ∞ ≤ (ω:ℕ∞ω) by simp) |>.comp t hv
  have hl : ContDiffAt ℝ ∞ (fun z => pair B (vector B U i (timeH H₀ z))) t :=
    post (W := X B →L[ℝ] ℝ) (pair B) hv
  exact ⟨ScalarModel.scaled_reg hd (hp.frame _ ht).oriented.2 hm
    ((hp.smooth ht).1.comp t hx) ((hp.op_reg ht).comp t hx) hv
    ((err_smooth hp.reg (hp.times ht)).comp t hx) hl,hm.mul contDiffAt_const⟩

lemma Regular.coord (hr : Regular B U i H₀ δ t) (hs : Tested B U i H₀ δ r t)
    (hx : |x| ≤ r) :
    ContDiffAt ℝ ∞ (Function.uncurry (RankOne.coord B U i H₀ δ)) (t,x) :=
  ScalarModel.out_reg (p := params B U i H₀ δ ∘ Prod.fst)
    (s := spanY B U i H₀ δ ∘ Prod.fst) (q := Prod.snd) (a := δ^5)
    ((Morse.Strip.direct hs x hx).coord) (hr.1.comp (t,x) contDiffAt_fst)
    (hr.2.comp (t,x) contDiffAt_fst) contDiffAt_snd

end Corner.RankOne
