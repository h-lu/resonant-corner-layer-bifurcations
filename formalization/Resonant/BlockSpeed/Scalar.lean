module
public import Resonant.LevelDrift.Bounds

@[expose] public noncomputable section
namespace Corner.BlockSpeed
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
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
open LevelDrift ReverseTransfer
variable {σ : Bool}
open EndGraph SpatialJet
variable {F₁ : ι → ℝ → Frame B k} {M₁ : ι → ℝ → MatrixR k}
    {Z₁ : ι → E k → E k} {p' : ℝ}

def scalar (k : ℕ) (s : ℝ) : MatrixR k := s • ContinuousLinearMap.id ℝ (E k)

lemma scalar_apply (s : ℝ) (x : E k) : scalar k s x = s • x := rfl

lemma sum (A : Cluster.Spectrum β U h) (ho : Ortho β T) (ξ : E k) :
    HasSum (fun i => (A.coeff i (T ξ))^2) (‖ξ‖^2) := by
  rw [← ho.norm,β.mass_self]
  exact A.sum_sq _

lemma spectral (hs : Cluster.Selected β U h u I T M a) (hc : 0 < c h) (hε : 0 ≤ ε)
    (he : ∀ μ ∈ I, (∃ f, WMode B.d U β.field c h μ f) → |μ-s| ≤ ε) :
    ‖M - scalar k s‖ ≤ ε := by
  obtain ⟨A,rfl,ht,_⟩ := hs.spectrum
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (sum A ht.ortho _) ((sum A ht.ortho x).mul_left (ε^2))
  by_cases hi : A.val i ∈ I
  · rw [_root_.sub_apply,scalar_apply,map_sub,map_smul,map_sub,map_smul,
      A.weighted (hs.inv x) i,smul_eq_mul,← sub_mul,mul_pow]
    have hh := he _ hi (A.normalized hc i)
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2)
      (sq_nonneg _)
  rw [ht.outside i hi,zero_pow (by decide : 2 ≠ 0)]
  positivity

lemma block (hh : 0 < H) (hs : Cluster.Selected β U (timeH H t) u (CenterRank.box H) T M a)
    (hε : 0 ≤ ε) (he : ∀ μ, LevelDrift.weighted β U H t μ → |μ-s| ≤ ε) :
    ‖M - scalar k s‖ ≤ ε :=
  spectral hs (BandTransfer.density_pos N (mul_pos hh (Real.exp_pos _))) hε
    (fun μ hμ hm => he μ ⟨hμ,hm⟩)

end Corner.BlockSpeed
