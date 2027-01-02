module
public import Resonant.PairJet.Small

@[expose] public noncomputable section
namespace Corner.PairScale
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
variable {A₀ : ChartData B 4} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B 4} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin 4 → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
variable {B₃ B₄ c₀ : ℝ} {D₃ : PairAxes.Two} {D₄ : ι → PairAxes.Two}
    {V₀ : ι → E 4 → E 4} {e₃ : Fin 4 → Packet 1}
open SpatialJet

open CircleFrame

lemma energy_bound (D : PairAxes.Two) (B C : ℝ) (x : E 4) :
    24 * |PairCubic.energy D B C x| ≤
      ‖iteratedFDeriv ℝ 3 (PairCubic.field D B C) 0‖ * ‖x‖^4 := by
  have hs := (PairCubic.smooth D B C).contDiffAt (x := 0)
  have ht := PairCubic.radial D B C x 4
  rw [Polarization.ray hs,ite_eq_left rfl,div_eq_iff (by positivity)] at ht
  have he := (iteratedFDeriv ℝ 4 (PairCubic.energy D B C) 0).le_opNorm (fun _ => x)
  rw [ht,norm_mul,Real.norm_eq_abs] at he
  rw [← PairCubic.gradient_eq,RadialJet.norm_gradient hs]
  norm_num [Nat.factorial] at he
  linarith

lemma coefficients (D : PairAxes.Two) (B C : ℝ) :
    |B| + |C| ≤ 2 * ‖iteratedFDeriv ℝ 3 (PairCubic.field D B C) 0‖ := by
  let u := CircleFrame.dir 0
  have hu : ‖u‖ = 1 := norm_dir _
  have h₁ := energy_bound D B C (D.join u 0)
  have h₂ := energy_bound D B C (D.join u u)
  rw [show ∀ a : ℝ, a^4 = (a^2)^2 from fun a => by ring,D.norm_join] at h₁ h₂
  simp only [PairCubic.energy,D.left,D.right,hu,norm_zero] at h₁ h₂
  norm_num at h₁ h₂
  rw [← abs_of_pos (show (0:ℝ)<24 by norm_num),← abs_mul,abs_le] at h₁ h₂
  cases le_total B 0 with
  | inl h => rw [abs_of_nonpos h]; cases le_total C 0 with
    | inl g => rw [abs_of_nonpos g]; linarith
    | inr g => rw [abs_of_nonneg g]; linarith
  | inr h => rw [abs_of_nonneg h]; cases le_total C 0 with
    | inl g => rw [abs_of_nonpos g]; linarith
    | inr g => rw [abs_of_nonneg g]; linarith

end Corner.PairScale
