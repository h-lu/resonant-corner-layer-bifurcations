module
public import Resonant.LevelDrift.Physical

@[expose] public noncomputable section
namespace Corner.LevelDrift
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

lemma positive (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hc : CentersAt R Y₀ L₁ n₁ m₁ k) (ht : Short R τ)
    (K : ℝ) :
    ∀ᶠ i in R.l, 0 ≤ τ i → ∀ μ, weighted β U (R.h i) (τ i) μ →
      |μ - copyAt L₁ (R.h i) (τ i) (n₁ i) (m₁ i) false| ≤ R.h i ^ K := by
  let q := max (K+1) 0
  filter_upwards [transfer G hc ht q,split_pos G.hv G.model G.waves
    (hc.mono fun _ h => h.1) ht.small q (le_max_right ..),R.scale,
    R.zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with i hh hj hs hi hp μ hm
  obtain ⟨σ,hσ⟩ := hh μ hm
  have he : |copyAt L₁ (R.h i) (τ i) (n₁ i) (m₁ i) σ -
      copyAt L₁ (R.h i) (τ i) (n₁ i) (m₁ i) false| ≤ R.h i ^ q := by
    cases σ
    · rw [sub_self,abs_zero]; exact Real.rpow_nonneg hs.1.le _
    exact hj hp
  have hq := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (show K+1 ≤ q from le_max_left ..)
  rw [Real.rpow_add_one hs.1.ne'] at hq
  refine ((abs_sub_le _ _ _).trans (add_le_add hσ he)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hi.le (Real.rpow_nonneg hs.1.le K)]

lemma physical_speed (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hc : CentersAt R Y₀ L₁ n₁ m₁ k) (ht : Short R τ)
    (p : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in R.l, R.h i ^ p/2 ≤ |τ i| → ∀ μ, weighted β U (R.h i) (τ i) μ →
      |μ - 2*ν₀.a*τ i| ≤ ε * |τ i| := by
  have ha := hc.mono fun _ h => h.1
  have h := eventually_all.mpr (fun σ => central G.hv G.model G.waves ha σ (p+1))
  filter_upwards [transfer G hc ht (p+1),h,increase G.hv G.model G.waves ha ht.small
    (half_pos hε),R.pos,R.zero.eventually (gt_mem_nhds (show 0 < ε/8 by positivity))]
    with i hh hd hv hp he hl μ hm
  obtain ⟨σ,hσ⟩ := hh μ hm
  have hj := hd σ
  rw [Real.norm_eq_abs] at hj
  have ht' := abs_le.mp (hv σ)
  unfold copyAt at hσ
  rw [Real.rpow_add_one hp.ne'] at hσ hj
  have hq := mul_le_mul_of_nonneg_left he.le (Real.rpow_nonneg hp.le p)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hσ,abs_le.mp hj,mul_le_mul_of_nonneg_left hl hε.le]

end Corner.LevelDrift
