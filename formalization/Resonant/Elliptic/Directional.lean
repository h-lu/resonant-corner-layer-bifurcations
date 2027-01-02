module
public import Resonant.Elliptic.Interior
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
public import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts

/-! Differentiation in a single direction, without any transversal
derivative assumption on the principal coefficients. -/
@[expose] public noncomputable section
namespace Corner.Elliptic
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
variable {N n : ℕ}
open LineDeriv
variable {O : Opens (E N)} {u : W O} {A : Coeff N} {V : Field N} {x : E N} {r : ℝ}

abbrev Form (N : ℕ) := E N →L[ℝ] E N →L[ℝ] ℝ
def op (A : Coeff N) (x : E N) : Form N := matrixBilinearForm (A x)

variable {e : E N} {D : E N → Form N}

structure RegularDirection (O : Opens (E N)) (A : Coeff N) (e : E N) (D : E N → Form N) :
    Prop where
  deriv : ∀ x ∈ O, HasLineDerivAt ℝ (op A) (D x) x e
  lip : ∃ K, LipschitzOnWith K D (O : Set (E N))

def SymmetricOn (O : Opens (E N)) (A : Coeff N) :=
  ∀ x ∈ O, ∀ v w : E N, op A x v w = op A x w v

def dirTest (φ : 𝓓(O,ℝ)) (e : E N) : 𝓓(O,ℝ) := ∂_{e} φ
def gradTest (φ : 𝓓(O,ℝ)) := gradient (φ : Field N)

lemma dirTest_eq (φ : 𝓓(O,ℝ)) (e x : E N) : dirTest φ e x = ⟪gradTest φ x,e⟫ := by
  rw [dirTest,TestFunction.lineDerivOp_apply,
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,gradTest,inner_gradient_left]

lemma line_clm {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y]
    {F : E N → X →L[ℝ] Y} {G : E N → X} {a : X →L[ℝ] Y} {b : X}
    (hF : HasLineDerivAt ℝ F a x e) (hG : HasLineDerivAt ℝ G b x e) :
    HasLineDerivAt ℝ (fun y => F y (G y)) (a (G x) + F x b) x e := by
  unfold HasLineDerivAt at *
  simpa only [zero_smul,add_zero] using hF.clm_apply hG

lemma line_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (v : X) (x e : E N) :
    HasLineDerivAt ℝ (fun _ => v) 0 x e := hasDerivAt_const _ v

lemma gradTest_line (φ : 𝓓(O,ℝ)) (e x : E N) :
    HasLineDerivAt ℝ (gradTest φ) (gradTest (dirTest φ e) x) x e := by
  have hh : Differentiable ℝ (gradTest φ) :=
    (φ.contDiff.gradient_right (m := 1) (by simp)).differentiable (by decide)
  have hg := (hh x).hasFDerivAt.hasLineDerivAt e
  suffices fderiv ℝ (gradTest φ) x e = gradTest (dirTest φ e) x by rwa [← this]
  apply (InnerProductSpace.toDual ℝ (E N)).injective
  ext v
  simp only [InnerProductSpace.toDual_apply_apply,← dirTest_eq]
  have hd : HasLineDerivAt ℝ (fun y => ⟪gradTest φ y,v⟫) ⟪fderiv ℝ (gradTest φ) x e,v⟫ x e := by
    unfold HasLineDerivAt at *
    simpa using hg.inner ℝ (hasDerivAt_const (0:ℝ) v)
  rw [← hd.lineDeriv]
  have he : (fun y => ⟪gradTest φ y,v⟫) = (dirTest φ v : Field N) :=
    funext fun y => (dirTest_eq φ v y).symm
  rw [he,dirTest,dirTest,dirTest,TestFunction.lineDerivOp_apply]
  exact TestFunction.lineDeriv_lineDerivOp_comm φ _ _ _

def component (A : Coeff N) (φ : 𝓓(O,ℝ)) (v : E N) (x : E N) :=
  op A x (gradTest φ x) v

lemma component_line (hd : RegularDirection O A e D) (φ : 𝓓(O,ℝ)) (v : E N)
    (hx : x ∈ O) :
    lineDeriv ℝ (component A φ v) x e =
      D x (gradTest φ x) v + op A x (gradTest (dirTest φ e) x) v := by
  unfold component
  simpa only [map_zero,add_zero,add_apply] using
    (line_clm (line_clm (hd.deriv x hx) (gradTest_line φ e x)) (line_const v x e)).lineDeriv

lemma gradTest_zero (φ : 𝓓(O,ℝ)) (hx : x ∉ tsupport (φ : Field N)) : gradTest φ x = 0 := by
  have hh := notMem_tsupport_iff_eventuallyEq.mp hx
  simp [gradTest,gradient,hh.fderiv_eq]

lemma component_support (A : Coeff N) (φ : 𝓓(O,ℝ)) (v : E N) :
    tsupport (component A φ v) ⊆ tsupport (φ : Field N) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  exact hy (by simp [component,gradTest_zero φ hn])

lemma component_lip (h : Bounds O A V) (hs : SymmetricOn O A) (φ : 𝓓(O,ℝ)) (v : E N) :
    ∃ L, LipschitzWith L (component A φ v) := by
  obtain ⟨K,hK⟩ := h.lip
  obtain ⟨a,_,ha,hLip⟩ := exists_lipschitzWith_matrixBilinearForm_eqOn hK
  obtain ⟨L,hL⟩ := exists_lipschitzWith_matrixBilinearForm_gradient hLip φ.contDiff
    φ.hasCompactSupport v
  have he : component A φ v = fun y => op a y v (gradTest φ y) := by
    funext y
    by_cases hy : y ∈ O
    · rw [component,hs y hy,op,op,ha hy]
    · simp [component,gradTest_zero φ (mt (fun h => φ.tsupport_subset h) hy)]
  rw [he]
  exact ⟨L,hL⟩

end Corner.Elliptic
