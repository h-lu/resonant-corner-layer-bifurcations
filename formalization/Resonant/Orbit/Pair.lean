module
public import Resonant.Orbit.Invert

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
open Strip
variable {F : Plane → ℝ} {i₀ j₀ : Axis} {I : Finset Index}

lemma Matches.zero (h : Matches T P 0) : P = T := by
  have e (g : space) : rotateL S 0 g = injectL S g := by
    apply J_injective S.L S.A
    rw [rotate_val,inject_val,action_zero]
  ext u : 1
  refine (rotate_dense S 0).induction_on (p := fun u => P u = T u) u
    (isClosed_eq P.continuous T.continuous) ?_
  intro f
  refine lift_test S fun g hg => ?_
  have he := h ⟨g,hg⟩ f
  rw [e,e] at he
  rw [e]
  exact he

lemma Matches.add {T₁ P₁ : Op S} (h : Matches T P r) (h₁ : Matches T₁ P₁ r) :
    Matches (T+T₁) (P+P₁) r := by
  intro g f
  simp only [add_apply,inner_add_right,h g f,h₁ g f]

lemma Matches.smul (h : Matches T P r) (s : ℂ) : Matches (s • T) (s • P) r := by
  intro g f
  simp only [smul_apply,inner_scale_right,h g f]

lemma Matches.sum {ι : Type*} {A : Finset ι} {T P : ι → Op S}
    (h : ∀ i ∈ A, Matches (T i) (P i) r) :
    Matches (∑ i ∈ A, T i) (∑ i ∈ A, P i) r := by
  intro g f
  simp only [sum_apply,inner_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi g f

lemma Matches.plus (h : Matches T P r) (a : ℝ) : Matches (plus S T a) (plus S P a) r := by
  intro g f
  simp only [plus_pair,h g f,rotate_val,inject_val,LinearIsometry.inner_map_map]

lemma matched_dyad (S : Scale) (y : H) (r : Param) :
    Matches (dyad S y) (dyad S (action r y)) r := by
  intro g f
  simp only [dyad_pair,rotate_val,inject_val,LinearIsometry.inner_map_map]

def rotateBlock (S : Scale) (I : Finset Index) (r : Param) :=
  ∑ q ∈ I, dyad S (action r (vector S.L q))

lemma matched_block (S : Scale) (I : Finset Index) (r : Param) :
    Matches (block S I) (rotateBlock S I r) r :=
  Matches.sum fun _ _ => matched_dyad _ _ _

lemma smooth_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (s : ℂ) : ContDiff ℝ ∞ (fun e : E => s • e) :=
  ((s • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).contDiff

lemma smooth_dyad (S : Scale) : ContDiff ℝ ∞ (dyad S) := by
  have h : ContDiff ℝ ∞ (innerSL ℂ (E := H)) :=
    smooth_additive (fun _ _ => map_add _ _ _) (innerSL ℂ).continuous
  have hs : ContDiff ℝ ∞ (fun g : graph S.A →L[ℂ] ℂ => ((period:ℂ)⁻¹) • g) :=
    smooth_scale (E := graph S.A →L[ℂ] ℂ) (period:ℂ)⁻¹
  have hl : ContDiff ℝ ∞ (fun y : H => ((period:ℂ)⁻¹) • ((innerSL ℂ y).comp (J S.A))) :=
    hs.comp (smooth_op h (contDiff_const (c := J S.A)))
  exact smooth_bilinear (E := StrongDual ℂ (graph S.A)) (F := graph S.A) (G := Op S)
    (ContinuousLinearMap.smulRightL ℂ (graph S.A) (graph S.A)) hl ((dual S).restrictScalars ℝ).contDiff

lemma smooth_block (S : Scale) (I : Finset Index) : ContDiff ℝ ∞ (rotateBlock S I) :=
  ContDiff.sum fun q _ => (smooth_dyad S).comp (smooth_action (test S.L q))


end Corner.Orbit
