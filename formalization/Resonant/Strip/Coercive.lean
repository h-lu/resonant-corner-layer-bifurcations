module
public import Resonant.Strip.Lower

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}
variable {u₀ u₁ : Triple} {i₀ j₀ : Axis} {r : Row} {P Q : Matrix}
variable {y y₁ : H} {u₂ v₂ : graph S.A} {D D' : graph S.A →L[ℂ] H}
variable {φ ψ : Plane → ℂ} {s₁ : ℂ}


def graphSize (S : Scale) (U : WaveJet) (p : Plane) : ℝ := size S p (triple U p)

lemma graphSize_eq (S : Scale) (U : WaveJet) (p : Plane) :
    graphSize S U p = sqFn U.val p + sqFn U.z p + sqFn U.x p + sqFn (times S.A U.val) p := by
  rw [sq_weight]
  rfl

lemma graphSize_int (hu : Represents u₂ U) :
    Integrable (graphSize S U) meridianMeasure ∧
    (∫ p, graphSize S U p ∂meridianMeasure) = ‖u₂‖^2 := by
  have h1 := sq_int hu.val.mem
  have h2 := sq_int hu.z.mem
  have h3 := sq_int hu.x.mem
  have h4 := sq_int hu.weight.mem
  rw [funext (graphSize_eq S U)]
  refine ⟨((h1.add h2).add h3).add h4,?_⟩
  rw [integral_add _ h4,integral_add _ h3,integral_add h1 h2,graph_norm]
  · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      hu.val.mass_eq hu.z.mass_eq) hu.x.mass_eq) hu.weight.mass_eq
  · exact h1.add h2
  · exact (h1.add h2).add h3

lemma ae_period : ∀ᵐ p ∂meridianMeasure, p.2 ∈ Ico 0 period := by
  unfold meridianMeasure
  exact (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ico)).mpr
    (Eventually.of_forall (fun _ => ae_restrict_mem measurableSet_Ico))

namespace Bound

variable (b : Bound S M h)

lemma coercive (u : graph S.A) :
    b.coef * ‖u‖^2 ≤ (⟪u,(central S M h + patch S M h) u⟫_ℂ).re + b.shift*‖J S.A u‖^2 := by
  let U := jet u
  have hu : Represents u U := realizes u
  obtain ⟨hi,he⟩ := graphSize_int (S := S) hu
  have hj := Integrates.blend_int (S := S) b.valid hu hu
  let g (p : Plane) := (blended S M h p (triple U p) (triple U p)).re
  have hg : Integrable g meridianMeasure := hj.integrable.re
  have hge : (∫ p, g p ∂meridianMeasure) = (⟪u,(central S M h + patch S M h) u⟫_ℂ).re :=
    (integral_re hj.integrable).trans (congrArg Complex.re hj.eq)
  rw [← he,← hge,← hu.val.mass_eq,mass,← integral_const_mul,← integral_const_mul,
    ← integral_add hg ((sq_int hu.val.mem).const_mul _)]
  exact integral_mono_ae (hi.const_mul _)
    (hg.add ((sq_int hu.val.mem).const_mul _)) (ae_period.mono fun p hp => b.lower p hp _)

lemma shifted (m : ℕ) (u : graph S.A) :
    b.coef*‖u‖^2 ≤ (⟪u,operator S M h m u⟫_ℂ).re + b.shift*‖J S.A u‖^2 := by
  rw [operator,plus_self]
  exact (b.coercive u).trans (add_le_add_left (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) _)

def problem (m : ℕ) : Problem S :=
  ⟨operator S M h m,b.valid.symm _ _,b.shift,b.coef,b.pos,b.shifted m⟩

def data (hs : S.L.potential = v.lower) (m : ℕ) : Realization v M h m :=
  ⟨S,b.problem m,fun hu hw => b.valid.form hs m hu hw⟩

end Bound


end Corner.Strip
