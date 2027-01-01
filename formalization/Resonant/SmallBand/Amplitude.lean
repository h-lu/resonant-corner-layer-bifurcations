module
public import Resonant.SmallBand.Multiplicity

@[expose] public noncomputable section
namespace Corner.SmallBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}


open Rungs
variable {A E : ℝ} {w f g : graph S.A} {Q : Problem S} {R : Resolution Q} {N : ℕ}
variable {e y : Meridian.H} {U V : Wave} {d d₁ d₂ : ℝ → ℂ} {F G : Line}

def integrate (U : Wave) (x : ℝ) := ∫ z, U z x

lemma section_int (hU : rapidWave U) (x : ℝ) : Integrable (fun z => U z x) := by
  obtain ⟨C,_,hb⟩ := (fast hU).bound
  exact (integrable_inv_one_add_sq.const_mul C).mono'
    (hU.1.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun z => hb z x)

lemma integral_dx (hU : rapidWave U) (x : ℝ) :
    HasDerivAt (integrate U) (integrate (dx U) x) x := by
  obtain ⟨C,_,hb⟩ := (fast (dx_rapid hU)).bound
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x z => U z x) (F' := fun x z => dx U z x)
    univ_mem (Eventually.of_forall fun x => (section_int hU x).aestronglyMeasurable)
    (section_int hU x) (section_int (dx_rapid hU) x).aestronglyMeasurable
    (Eventually.of_forall fun z x _ => hb z x) (integrable_inv_one_add_sq.const_mul C)
    (Eventually.of_forall fun z x _ => has_dx hU z x)).2

lemma smooth_integral (hU : rapidWave U) : Carrier.Circular (integrate U) := by
  refine ⟨contDiff_infty.mpr ?_,fun x => ?_⟩
  · intro n
    induction n generalizing U with
    | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        fun x => (integral_dx hU x).continuousAt)
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv,show deriv (integrate U) = integrate (dx U)
        from funext fun x => (integral_dx hU x).deriv]
      exact ⟨fun x => (integral_dx hU x).differentiableAt,by simp,ih (dx_rapid hU)⟩
  exact integral_congr_ae (Eventually.of_forall fun z => hU.2.1 z x)

def amplitude (S : Scale) (U : Wave) := integrate (axial (S.L.φ 0) * U)

lemma axial_zero (S : Scale) : rapidWave (axial (S.L.φ 0)) :=
  axial_rapid (S.L.smooth 0) (S.L.tail 0)

lemma circular (S : Scale) (hU : rapidWave U) : Carrier.Circular (amplitude S U) :=
  smooth_integral (mul_rapid (axial_zero S) hU)

lemma sum_amplitude (S : Scale) {V : Fin 3 → Wave} (hv : ∀ i, rapidWave (V i))
    (c : Fin 3 → ℂ) (x : ℝ) :
    amplitude S (∑ i, c i • V i) x = ∑ i, c i * amplitude S (V i) x := by
  simp only [amplitude,integrate,Pi.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_left_comm (axial _ _ _) (c _)]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  intro i _
  exact (section_int (mul_rapid (axial_zero S) (hv i)) x).const_mul _

end Corner.SmallBand
