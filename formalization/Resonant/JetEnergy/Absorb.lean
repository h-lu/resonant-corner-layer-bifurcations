module
public import Resonant.JetEnergy.Approx

@[expose] public noncomputable section
namespace Corner.JetEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}

lemma twice_small {K : ι → Op B} (hK : Cost R false K) (hw : Cost R true W₀) :
    ∀ᶠ i in R.l, ∀ v : X B, ‖K i ((2:ℝ) • (W₀ i*v))‖ ≤ (1/2:ℝ) * ‖v‖ := by
  have hc := ((norm_cost hw).mul_left (norm_cost hK)).mul (Cost.const R (2:ℝ))
  filter_upwards [(flat_zero hc).eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with i hi v
  refine ((K i).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos two_pos]
  calc
    _ ≤ ‖K i‖ * (2 * (‖W₀ i‖ * ‖v‖)) := by gcongr; exact norm_mul_le _ _
    _ = ‖K i‖ * ‖W₀ i‖ * 2 * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)

lemma absorb {K : ι → Op B} (hK : Cost R false K) (hw : Cost R true W₀)
    (hq : Cost R false Q)
    (he : ∀ᶠ i in R.l, V i + K i ((2:ℝ) • (W₀ i*V i)) = Q i) :
    Approx R V Q := by
  have hv : Cost R false V := by
    refine Cost.of_le (Rate.prod (Rate.const R two_pos.le) hq
      (Eventually.of_forall fun _ => norm_nonneg _)) ?_
    filter_upwards [twice_small hK hw,he] with i hi hi'
    have hh := norm_add_le (Q i) (-(K i ((2:ℝ) • (W₀ i*V i))))
    rw [← sub_eq_add_neg,sub_eq_iff_eq_add.mpr hi'.symm,norm_neg] at hh
    linarith [hi (V i)]
  have hf := apply_right hK ((hw.mul hv).smul (Cost.const R (2:ℝ)))
  refine ⟨hq,((Cost.zero R true).sub hf).congr ?_⟩
  filter_upwards [he] with i hi
  rw [← hi]
  abel

lemma with_term {K : ι → Op B} {F G : ι → X B} (hK : Cost R false K)
    (hw : Cost R true W₀) (hf : Approx R F G)
    (he : ∀ᶠ i in R.l, V i + K i (F i + (2:ℝ) • (W₀ i*V i)) = 0) :
    Approx R V (fun i => 0 - K i (G i)) := by
  have hb := (Approx.refl (Cost.zero R false)).sub (hf.op hK)
  refine (absorb hK hw hb.left ?_).trans hb
  filter_upwards [he] with i hi
  rw [map_add] at hi
  rw [eq_sub_iff_add_eq,add_assoc,add_comm (K i ((2:ℝ) • _))]
  exact hi

end Corner.JetEnergy
