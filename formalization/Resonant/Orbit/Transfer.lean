module
public import Resonant.Orbit.Regular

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

variable {T P : Op S} {D : Param → Op S}

def injectL (S : Scale) : space →ₗ[ℂ] graph S.A where
  toFun f := Meridian.lift S f.property
  map_add' f g := by
    apply J_injective S.L S.A
    rw [map_add]
    exact readL.map_add f g
  map_smul' s f := by
    apply J_injective S.L S.A
    rw [map_smul]
    exact readL.map_smul s f

def rotateL (S : Scale) (r : Param) := (injectL S).comp (turn r)

lemma inject_val (S : Scale) (f : space) : J S.A (injectL S f) = rep f.val := rfl
lemma rotate_val (S : Scale) (f : space) (r : Param) :
    J S.A (rotateL S r f) = action r (rep f.val) := (act f.property _).symm

lemma rotate_dense (S : Scale) (r : Param) : DenseRange (rotateL S r) := by
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f,hf,he⟩ := approximate S u hε
  obtain ⟨g,hg,rfl⟩ := onto r hf
  exact ⟨_,⟨⟨_,hg⟩,rfl⟩,by rwa [dist_eq_norm]⟩

def Matches (T P : Op S) (r : Param) := ∀ g f : space,
  ⟪rotateL S r g,P (rotateL S r f)⟫_ℂ = ⟪injectL S g,T (injectL S f)⟫_ℂ

lemma Matches.bound (he : Matches T P r) (hT : Strong T) :
    ∃ C, ∀ f : space, ‖injectL S f‖ ≤ C * ‖rotateL S r f‖ := by
  obtain ⟨c,hc,hb⟩ := hT
  refine ⟨Real.sqrt (‖P‖ / c),fun f => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
  refine (hb _).trans ?_
  rw [← he f f]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (rotateL S r f) (P (rotateL S r f))).trans ?_)
  rw [sq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)

def back (S : Scale) (r : Param) : Op S := (injectL S).extendOfNorm (rotateL S r)

lemma Matches.back_rotate (he : Matches T P r) (hT : Strong T) (f : space) :
    back S r (rotateL S r f) = injectL S f :=
  LinearMap.extendOfNorm_eq (rotate_dense S r) (he.bound hT) _

lemma Matches.back_val (he : Matches T P r) (hT : Strong T) (u : graph S.A) :
    action r (J S.A (back S r u)) = J S.A u := by
  refine (rotate_dense S r).induction_on (p := fun u => action r (J S.A (back S r u)) = J S.A u)
    u (isClosed_eq (by fun_prop) (J S.A).continuous) ?_
  intro f
  rw [he.back_rotate hT,inject_val,rotate_val]

lemma Matches.back_pair (he : Matches T P r) (hT : Strong T) (g : space) (u : graph S.A) :
    ⟪rotateL S r g,P u⟫_ℂ = ⟪injectL S g,T (back S r u)⟫_ℂ := by
  refine (rotate_dense S r).induction_on (p := fun u =>
    ⟪rotateL S r g,P u⟫_ℂ = ⟪injectL S g,T (back S r u)⟫_ℂ) u
    (isClosed_eq (continuous_const.inner P.continuous)
      (continuous_const.inner (T.continuous.comp (back S r).continuous))) ?_
  intro f
  rw [he.back_rotate hT,he g f]



lemma Matches.solve (he : Matches T P r) (hT : Strong T) (hP : P.IsInvertible)
    (hu : T v₀ = dual S y) :
    action r (J S.A v₀) = J S.A (P.inverse (dual S (action r y))) := by
  let u := P.inverse (dual S (action r y))
  have hp : P u = dual S (action r y) := (hP.inverse_apply_eq.mp rfl).symm
  have h : T (back S r u) = T v₀ := by
    refine lift_test S fun f hf => ?_
    change ⟪injectL S ⟨f,hf⟩,T (back S r u)⟫_ℂ = ⟪injectL S ⟨f,hf⟩,T v₀⟫_ℂ
    rw [← he.back_pair hT,hp,hu,dual_pair,dual_pair,rotate_val,inject_val]
    exact (action r).inner_map_map _ _
  have hh : back S r u = v₀ := by
    exact (hT.invert.inverse_apply_eq.mpr h.symm).symm.trans (hT.invert.inverse_apply_eq.mpr rfl)
  rw [← hh,he.back_val hT]


end Corner.Orbit
