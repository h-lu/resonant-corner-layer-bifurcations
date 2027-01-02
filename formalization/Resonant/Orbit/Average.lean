module
public import Resonant.Orbit.Criterion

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


abbrev Test := H →L[ℂ] ℂ
abbrev Ops := H →L[ℂ] H
abbrev Obs := Ops →L[ℂ] ℂ

def average (L : Test) (y : H) (p : Plane) := L (translate p y)

lemma average_period (L : Test) (y : H) (z : ℝ) :
    Function.Periodic (fun x => average L y (z,x)) period := by
  intro x
  have he : (z,x+period) = (z,x) + (0,period) := by simp [Prod.mk_add_mk]
  simp only [average,he,← translate_add,translate_period]

lemma rapid_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Plane → E} (hA : ∀ p, ‖A p‖ ≤ 1)
    {D : Param → E →L[ℂ] ℂ} (hD : ContDiff ℝ ∞ D)
    {G : Plane → ℂ} (he : ∀ p r, D r (A p) = phase (p.1*r.2)*G (r.1+p))
    (hp : ∀ z, Function.Periodic (fun x => G (z,x)) period) : rapidWave (Function.curry G) := by
  let L (p : Plane) : (E →L[ℂ] ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ (A p)).restrictScalars ℝ
  have hl (p : Plane) : ‖L p‖ ≤ 1 := by
    refine (L p).opNorm_le_bound zero_le_one fun F => ?_
    rw [one_mul]
    exact (F.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hA p))
  have hd : Detect L G 0 := by
    refine ⟨D,hD,fun p r => ?_⟩
    rw [pow_zero,one_mul]
    exact he p r
  exact hd.rapid hl hp

lemma trans_phase (p : Plane) (r : Param) (y : H) :
    translate p (action r y) =
      phase (p.1*r.2) • action (0,r.2) (translate (r.1+p) y) := by
  obtain ⟨q,t⟩ := r
  rw [translate_eq,translate_eq,compose,compose]
  simp [Prod.mk_add_mk,phase_zero,mul_comm,add_comm]

lemma smooth_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (A : E →L[ℂ] F) : ContDiff ℝ ∞ A :=
  (A.restrictScalars ℝ).contDiff

lemma smooth_evaluation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {v : Param → E} (hv : ContDiff ℝ ∞ v) {K : ℝ → E →L[ℂ] ℂ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun r => (K r.2).comp (ContinuousLinearMap.apply ℂ E (v r))) := by
  let A : E →L[ℂ] (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E
  have hA := smooth_linear (E := E) (F := (E →L[ℂ] E) →L[ℂ] E) A
  have hu := hA.comp hv
  exact smooth_op (E := E →L[ℂ] E) (F := E) (G := ℂ) (hK.comp contDiff_snd) hu

variable {L : Test} {K : ℝ → Test}

theorem average_rapid (hy : Smooth y) (hK : ContDiff ℝ ∞ K)
    (he : ∀ t y, K t (action (0,t) y) = L y) : rapidWave (Function.curry (average L y)) := by
  let A : H →L[ℂ] Ops →L[ℂ] H := ContinuousLinearMap.apply ℂ H
  refine rapid_family (A := translate) translate_norm (D := fun r => (K r.2).comp (A (action r y)))
    (smooth_evaluation hy.global hK) ?_
    (average_period _ _)
  intro p r
  change K r.2 (translate p (action r y)) = _
  rw [trans_phase,map_smul,he]
  rfl

end Corner.Orbit
