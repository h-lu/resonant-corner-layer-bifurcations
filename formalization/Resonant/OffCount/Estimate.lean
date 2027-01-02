module
public import Resonant.CenterMotion.Window

@[expose] public noncomputable section
namespace Corner.OffCount
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {A' : Cluster.Spectrum β U t} {G : Band A I n} {G' : Band A' J m}

lemma upper (hI : ∀ i, A.val i ∈ I → A.val i ≤ a) (G : Band A I n) (x : E n) :
    β.mass (G.put (G.block x)) (G.put x) ≤ a * β.mass (G.put x) (G.put x) := by
  refine hasSum_le ?_ (A.parseval _ _) ((A.parseval _ _).mul_left a)
  intro i
  rw [A.weighted (G.invariant x),mul_assoc]
  by_cases hi : A.val i ∈ I
  · exact mul_le_mul_of_nonneg_right (hI i hi) (mul_self_nonneg _)
  rw [G.outside hi x]
  simp

lemma lower (hJ : ∀ i, A.val i ∉ I → b ≤ A.val i) (G : Band A I n)
    (he : Acts h A.base v (β.density*p)) (hz : get β n G.put v = 0) :
    b * β.mass v v ≤ β.mass p v := by
  refine hasSum_le ?_ ((A.parseval v v).mul_left b) (A.parseval p v)
  intro i
  rw [A.weighted he,mul_assoc]
  by_cases hi : A.val i ∈ I
  · rw [G.spans.zero hi hz]
    simp
  exact mul_le_mul_of_nonneg_right (hJ i hi) (mul_self_nonneg _)

lemma form (q v : X B) : β.mass (q*v) v ≤ ‖q‖ * β.mass v v := by
  apply le_trans (le_abs_self _)
  rw [← include_norm,sq,← mul_assoc]
  exact (abs_real_inner_le_norm (includeX β (q*v)) (includeX β v)).trans
    (mul_le_mul_of_nonneg_right (include_mul β q v) (norm_nonneg _))

lemma reverse (E : Transport β h u t w q r) (hr : 0 < r) :
    Transport β t w h u (-(r • q)) r⁻¹ := by
  intro v p
  rw [E,neg_mul,smul_mul_assoc,smul_add,smul_inv_smul₀ hr.ne',
    add_assoc,neg_add_cancel,add_zero]

end Corner.OffCount
