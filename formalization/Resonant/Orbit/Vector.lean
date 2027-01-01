module
public import Resonant.Orbit.Family

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}


def orbit (y : H) (r : Param) := action r y

lemma Smooth.global (hy : Smooth y) : ContDiff ℝ ∞ (orbit y) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  have h₀ : ContDiffAt ℝ ∞ (fun q => action (q-r) y) r := by
    refine ContDiffAt.comp (g := orbit y) (f := fun q => q-r) r ?_
      (contDiffAt_id.sub contDiffAt_const)
    rw [sub_self]
    exact hy
  have h₁ : ContDiff ℝ ∞ (fun q : Param => phase (-((q-r).2*r.1.1))) :=
    phase_smooth.comp (by fun_prop)
  have he (q : Param) :
      orbit y q = phase (-((q-r).2*r.1.1)) • action r (action (q-r) y) := by
    rw [compose,add_sub_cancel,← mul_smul,← phase_add,neg_add_cancel,phase_zero,one_smul]
    rfl
  rw [funext he]
  exact h₁.contDiffAt.smul
    (((action r).toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp r h₀)

def translate (p : Plane) := (action (p,0)).toContinuousLinearMap

lemma translate_eq (p : Plane) (y : H) : translate p y = action (p,0) y := rfl
lemma translate_smooth (hy : Smooth y) : ContDiff ℝ ∞ (fun p => translate p y) :=
  hy.global.comp (contDiff_id.prodMk contDiff_const)

lemma translate_norm (p : Plane) : ‖translate p‖ ≤ 1 :=
  (translate p).opNorm_le_bound zero_le_one fun y => by
    rw [translate_eq,LinearIsometry.norm_map,one_mul]

lemma translate_add (p q : Plane) (y : H) :
    translate p (translate q y) = translate (p+q) y := by
  rw [translate_eq,translate_eq,translate_eq,compose]
  simp [phase_zero,Prod.mk_add_mk]

lemma translate_zero (y : H) : translate 0 y = y := action_zero _

lemma translate_period (y : H) : translate (0,period) y = y := by
  refine induction (P := fun y => translate (0,period) y = y)
    (isClosed_eq (translate _).continuous continuous_id) (fun f hf => ?_) y
  rw [translate_eq,act hf]
  apply congrArg rep
  funext z x
  simp [move_apply,phase_zero,hf.2.1 z x]

def grad (p : Plane) (y : H) : H := fderiv ℝ (orbit y) 0 (p,0)

lemma moved_grad (hy : Smooth y) (p : Plane) (r : Param) :
    action r (grad p y) = fderiv ℝ (orbit y) r (p,0) := by
  let L := (action r).toContinuousLinearMap.restrictScalars ℝ
  let A : Plane →L[ℝ] Param := ContinuousLinearMap.inl ℝ _ _
  have he : (fun q => L (orbit y (A q))) = fun q => orbit y (r+A q) := by
    funext q
    change action r (action (q,0) y) = _
    rw [compose]
    simp only [zero_mul,phase_zero,one_smul]
    rfl
  have hd (r : Param) := (hy.global.differentiable (by simp) r).hasFDerivAt
  have h₁ := L.hasFDerivAt.comp (0:Plane) ((hd (A 0)).comp _ A.hasFDerivAt)
  have h₂ := (hd (r+A 0)).comp (0:Plane) (A.hasFDerivAt.const_add r)
  have hh := h₁.unique (by rw [Function.comp_def,Function.comp_def,he]; exact h₂)
  rw [map_zero,add_zero] at hh
  exact congrArg (fun B : Plane →L[ℝ] H => B p) hh

lemma Smooth.grad (hy : Smooth y) (p : Plane) : Smooth (grad p y) := by
  unfold Smooth
  simp_rw [moved_grad hy]
  exact ((hy.global.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffAt

lemma grad_z (hy : Smooth y) (z x : ℝ) :
    HasDerivAt (fun t => translate (t,x) y) (translate (z,x) (grad (1,0) y)) z := by
  rw [translate_eq,moved_grad hy]
  exact (hy.global.differentiable (by simp) ((z,x),0)).hasFDerivAt.comp_hasDerivAt z
    (((hasDerivAt_id' z).prodMk (hasDerivAt_const z x)).prodMk (hasDerivAt_const z (0:ℝ)))

lemma grad_x (hy : Smooth y) (z x : ℝ) :
    HasDerivAt (fun t => translate (z,t) y) (translate (z,x) (grad (0,1) y)) x := by
  rw [translate_eq,moved_grad hy]
  exact (hy.global.differentiable (by simp) ((z,x),0)).hasFDerivAt.comp_hasDerivAt x
    (((hasDerivAt_const x z).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x (0:ℝ)))


end Corner.Orbit
