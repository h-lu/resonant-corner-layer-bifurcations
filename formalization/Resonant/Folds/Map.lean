module
public import Resonant.Folds.Compact
public import TauCeti.Analysis.Fredholm.CompactPerturbation

/-! In this file and in the augmented system, a = h³.
The scalar spectral variable is unscaled. -/
@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}

def mean (B : Base N) : X B :=
  res B (f := B.d.p) (fun x hx => (B.ok.mean_smooth x hx).continuousAt.continuousWithinAt)

def gap (B : Base N) : X B :=
  res B (f := B.d.q) (fun x hx => (B.ok.gap_smooth x hx).continuousAt.continuousWithinAt)

@[simp] lemma mean_apply (B : Base N) (x : B.d.closed) : mean B x = B.d.p x := rfl
@[simp] lemma gap_apply (B : Base N) (x : B.d.closed) : gap B x = B.d.q x := rfl

def restricted (B : Base N) (hg : Smooth B.d.closed g) : X B :=
  res B (f := g) (fun x hx => (hg x hx).continuousAt.continuousWithinAt)

@[simp] lemma restricted_apply (B : Base N) (hg : Smooth B.d.closed g) (x : B.d.closed) :
    restricted B hg x = g x := rfl

def rhs (a : ℝ) (u z : X B) := a • u + (gap B + z)^2 - (u-mean B)^2
def eqn (a : ℝ) (u z : X B) := a • u - S B (rhs a u z)
def V (a : ℝ) (u : X B) := a • (1 : X B) - (2:ℝ) • (u-mean B)
def op (a : ℝ) (v : X B) : X B →L[ℝ] X B :=
  a • ContinuousLinearMap.id ℝ (X B) - (S B).comp (ContinuousLinearMap.mul ℝ (X B) v)
def L (a : ℝ) (u : X B) := op a (V a u)
def D (u : X B) := u - S B u

lemma op_apply (a : ℝ) (v w : X B) : op a v w = a • w - S B (v*w) := rfl
lemma L_apply (a : ℝ) (u w : X B) : L a u w = a • w - S B (V a u*w) := rfl
lemma L_explicit (a : ℝ) (u w : X B) :
    L a u w = a • D w + (2:ℝ) • S B ((u-mean B)*w) := by
  rw [L_apply,V,D,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,map_sub,map_smul,map_smul,
    smul_sub,sub_sub_eq_add_sub]
  abel

lemma eqn_explicit (a : ℝ) (u z : X B) :
    eqn a u z = a • D u + S B ((u-mean B)^2 - (gap B+z)^2) := by
  rw [eqn,rhs,D,map_sub,map_sub,map_add,map_smul,smul_sub]
  abel

lemma rhs_apply (a : ℝ) (u z : X B) (x : B.d.closed) :
    rhs a u z x = a*u x + (B.d.q x + z x)^2 - (u x-B.d.p x)^2 := by simp [rhs]

lemma V_apply (a : ℝ) (u : X B) (x : B.d.closed) :
    V a u x = a - 2*(u x-B.d.p x) := by simp [V]

lemma first_rep (ha : 0 < a) (he : a • u = S B v) :
    ∃ f : Field N, ContDiff ℝ 1 f ∧ ∀ x : B.d.closed, f x = u x := by
  refine ⟨fun x => a⁻¹ * smoothRep v x,contDiff_const.mul (rep_smooth v),?_⟩
  intro x
  change a⁻¹ * smoothRep v x = _
  rw [← S_rep,← he,ContinuousMap.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ ha.ne']

lemma second_rep (ha : 0 < a) (he : a • u = S B v)
    (hf : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 f x) (hv : ∀ x : B.d.closed, f x = v x) :
    ∃ g : Field N, ClassicalField B.d g ∧ (∀ x : B.d.closed, g x = u x) ∧
      ∀ x : B.d.closed, a*(g x-Lap g x) = v x := by
  have h : S B (a⁻¹ • v) = u := by rw [map_smul,← he,inv_smul_smul₀ ha.ne']
  obtain ⟨g,hg,hg',h'⟩ := S_classical B (f := fun x => a⁻¹*f x)
    (fun x hx => contDiffAt_const.mul (hf x hx)) (a⁻¹ • v)
    (fun x => by rw [hv x]; rfl)
  rw [h] at hg'
  refine ⟨g,hg,hg',fun x => ?_⟩
  rw [h' x,ContinuousMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ ha.ne']

lemma classical_eq (ha : 0 < a) (hf : ClassicalField B.d f)
    (hu : ∀ x : B.d.closed, f x = u x)
    (he : ∀ x : B.d.closed, a*(f x-Lap f x) = v x) :
    a • u = S B v := by
  have h : u = res B (classical_cont hf) := by ext x; exact (hu x).symm
  have h' := S_original B hf (a⁻¹ • v) fun x => by
    rw [ContinuousMap.smul_apply,smul_eq_mul,← he,inv_mul_cancel_left₀ ha.ne']
  rw [h,← h',map_smul,smul_inv_smul₀ ha.ne']

end Corner.Folds
