module
public import Resonant.LevelDrift.Central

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

def weighted (β : Weight B) (U : Family N) (H t μ : ℝ) :=
  μ ∈ CenterRank.box H ∧ ∃ f, WMode B.d U β.field (density N) (timeH H t) μ f

def copyAt (L : Corner.Levels) (H t : ℝ) (n m : ℕ) (σ : Bool) :=
  L (timeH H t) n m σ

lemma transfer (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hc : CentersAt R Y₀ L₁ n₁ m₁ k) (ht : Short R τ)
    (K : ℝ) :
    ∀ᶠ i in R.l, ∀ μ, weighted β U (R.h i) (τ i) μ →
      ∃ σ, |μ - copyAt L₁ (R.h i) (τ i) (n₁ i) (m₁ i) σ| ≤ R.h i ^ K := by
  obtain ⟨S,H,_⟩ := G.data
  let q := max K 9
  have he : Tendsto (fun i => R.h i ^ 9) R.l (𝓝 0) := by simpa using R.zero.pow 9
  filter_upwards [H.protect (Isolate.move ht.small) (q+1),smaller ht.small 1 q,
    moved G.hv G.model G.waves G.sep ht (hc.mono fun _ h => h.1),
    he.eventually (gt_mem_nhds H.pos),R.scale] with i hp hu hm hs hi μ hw
  obtain ⟨hl,f,hf⟩ := hw
  have hμ : |μ| ≤ R.h i ^ 9 := abs_le.mpr hl
  obtain ⟨a,u,ha,hb⟩ := hp _ _ hf (by linarith [H.pos])
  rw [_root_.one_mul] at hu
  have hx := hb.le.trans hu
  have hj : R.h i ^ q ≤ R.h i ^ 9 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 (by norm_num [q])
  obtain ⟨σ,rfl⟩ := hm _ _ ha (by linarith [abs_sub_abs_le_abs_sub a μ])
  refine ⟨σ,?_⟩
  rw [abs_sub_comm]
  exact hx.trans (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 (le_max_left ..))

end Corner.LevelDrift
