module
public import Resonant.Surface.Support
public import Resonant.Physical.Density

@[expose] public noncomputable section
namespace Corner.Surface
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}

abbrev H (D : Set (E N)) := Lp ℝ 2 ((area N).restrict D)
abbrev Vectors (D : Set (E N)) := Lp (E N) 2 ((area N).restrict D)
abbrev Jet (D : Set (E N)) := WithLp 2 (H D × Vectors D)

def value (D : Set (E N)) : Jet D →L[ℝ] H D := WithLp.fstL 2 ℝ _ _
def vector (D : Set (E N)) : Jet D →L[ℝ] Vectors D := WithLp.sndL 2 ℝ _ _

def Rep (d : Data N) (u : Jet D) (f : Field N) : Prop :=
  C2 D f ∧ ⇑(value D u) =ᵐ[(area N).restrict D] f ∧ ⇑(vector D u) =ᵐ[(area N).restrict D] grad d f

lemma mem {B : Type*} [NormedAddCommGroup B] {f : E N → B} (hd : Geometry d)
    (hD : Label d D) (hf : ContinuousOn f D) : MemLp f 2 ((area N).restrict D) :=
  (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable (Locality.label_compact hd hD).measurableSet)).mpr
      (integral hd hD (hf.norm.pow 2))

lemma represent (hd : Geometry d) (hD : Label d D) (hf : C2 D f) :
    ∃ u : Jet D, Rep d u f := by
  have he := mem hd hD hf.cont
  have hg := mem hd hD (grad_cont hd hD hf)
  exact ⟨WithLp.toLp 2 (he.toLp f,hg.toLp _),hf,he.coeFn_toLp,hg.coeFn_toLp⟩

variable {u₁ u₂ : Jet D}

lemma Rep.zero (d : Data N) (D : Set (E N)) : Rep d (0 : Jet D) 0 := by
  refine ⟨fun _ _ => contDiffAt_const,Lp.coeFn_zero ..,(Lp.coeFn_zero ..).trans ?_⟩
  filter_upwards with y
  apply ext_inner_right ℝ
  intro e
  simp [grad,tang_inner]

lemma Rep.add (hD : MeasurableSet D) (h₁ : Rep d u₁ f) (h₂ : Rep d u₂ g) : Rep d (u₁+u₂) (f+g) := by
  refine ⟨fun y hy => (h₁.1 _ hy).add (h₂.1 _ hy),?_,?_⟩
  · rw [map_add]
    exact (Lp.coeFn_add ..).trans (h₁.2.1.add h₂.2.1)
  rw [map_add]
  refine (Lp.coeFn_add ..).trans ((h₁.2.2.add h₂.2.2).trans ?_)
  filter_upwards [ae_restrict_mem hD] with y hy
  apply ext_inner_right ℝ
  intro e
  rw [Pi.add_apply,inner_add_left,grad,grad,grad,tang_inner,tang_inner,tang_inner,
    fderiv_add ((h₁.1 _ hy).differentiableAt (by decide)) ((h₂.1 _ hy).differentiableAt (by decide))]
  rfl

lemma Rep.smul (hD : MeasurableSet D) (h₁ : Rep d u₁ f) (c : ℝ) :
    Rep d (c • u₁) (c • f) := by
  refine ⟨fun _ hy => (h₁.1 _ hy).const_smul c,?_,?_⟩
  · rw [map_smul]
    exact (Lp.coeFn_smul ..).trans (h₁.2.1.const_smul c)
  rw [map_smul]
  refine (Lp.coeFn_smul ..).trans ((h₁.2.2.const_smul c).trans ?_)
  filter_upwards [ae_restrict_mem hD] with y hy
  apply ext_inner_right ℝ
  intro e
  rw [Pi.smul_apply,real_inner_smul_left,grad,grad,tang_inner,tang_inner,
    fderiv_const_smul ((h₁.1 _ hy).differentiableAt (by decide))]
  rfl

lemma Rep.unique (hd : Geometry d) (hD : Label d D)
    (h₁ : Rep d u₁ f) (h₂ : Rep d u₁ g) : EqOn f g D :=
  eq_of_ae hd hD h₁.1.cont h₂.1.cont (h₁.2.1.symm.trans h₂.2.1)

lemma Rep.pair (h₁ : Rep d u₁ f) (h₂ : Rep d u₂ g) :
    ⟪value D u₁,value D u₂⟫ = surfacePair D f g := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h₁.2.1,h₂.2.1] with x hx hy
  simp [hx,hy,mul_comm]

lemma Rep.dirichlet (h₁ : Rep d u₁ f) (h₂ : Rep d u₂ g) :
    ⟪vector D u₁,vector D u₂⟫ = energy d D f g := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h₁.2.2,h₂.2.2] with x hx hy
  rw [hx,hy]

end Corner.Surface
