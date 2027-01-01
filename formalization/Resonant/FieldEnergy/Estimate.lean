module
public import Resonant.FieldEnergy.Block

@[expose] public noncomputable section
namespace Corner.FieldEnergy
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
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}

def loss (P : Cluster.System B k) (a : ℝ) :=
  |a| * (‖emb B‖^2 * ‖P.frame‖^2 * (‖P.frame‖ + ‖P.inv‖))

lemma nonneg (P : Cluster.System B k) (a : ℝ) : 0 ≤ loss P a := by
  unfold loss
  positivity

lemma loss_cost (H : FamilyBounds R β U c S₀ A₁) :
    Cost R false (fun i => loss ((A₁ i).sys 0) (c (R.h i))) := by
  have hf := norm_cost H.frame
  have hg := norm_cost H.inv
  have hc := norm_cost H.weight
  apply (hc.mul (((Cost.const R (‖emb B‖^2)).mul (hf.mul hf)).mul (hf.add hg))).congr
  exact Eventually.of_forall fun _ => by simp [loss,sq]

lemma test_bound (H : Present β U c h I A₀) (hξ : ‖ξ‖ ≤ 1) (hε : 0 ≤ ε)
    (hf : ClassicalField B.d f) (hf' : ‖coeffs B.d β.field c h (A₀.basis 0) f‖ ≤ ε)
    (hq : SupLE B.d (discrepancy B U β h (A₀.basis 0) ξ η f) ε) :
    |c h * pairing B.d (A₀.basis 0) ξ f -
      c h * pair B (input (A₀.sys 0) ξ^2) (response (A₀.sys 0) ξ)| ≤ loss (A₀.sys 0) (c h) * ε := by
  let P := A₀.sys 0
  let w := res B (classical_cont hf)
  have hw : Reduce.Realizes B f w := fun _ => rfl
  obtain ⟨q,hq'⟩ := error_real H hf ξ η
  have hb : ‖q‖ ≤ ε := by
    apply (ContinuousMap.norm_le _ hε).mpr
    exact fun y => by rw [Real.norm_eq_abs,← hq' y]; exact hq _ y.2
  have hd : ‖w - response P ξ‖ ≤ (‖P.frame‖ + ‖P.inv‖) * ε := by
    rw [remove H hf hw hq',add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((P.frame.le_opNorm _).trans ?_)
      ((P.inv.le_opNorm _).trans ?_))
    · exact mul_le_mul_of_nonneg_left hf' (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have hx : ‖input P ξ‖ ≤ ‖P.frame‖ := (P.frame.le_opNorm ξ).trans
    (mul_le_of_le_one_right (norm_nonneg _) hξ)
  have hl : ‖emb B (input P ξ^2)‖ ≤ ‖emb B‖ * ‖P.frame‖^2 := by
    refine ((emb B).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [sq,sq]
    exact (norm_mul_le ..).trans (mul_le_mul hx hx (norm_nonneg _) (norm_nonneg _))
  have hu := ((emb B).le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [pairing_rep H hw,← mul_sub,← map_sub,abs_mul,pair_inner,loss]
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_mul hl hu (norm_nonneg _) (by positivity))) (abs_nonneg _)).trans ?_
  dsimp [P]
  exact le_of_eq (by ring)

end Corner.FieldEnergy
