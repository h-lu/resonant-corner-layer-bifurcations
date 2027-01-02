module
public import Resonant.CenterMotion.Setting

@[expose] public noncomputable section
namespace Corner.CenterMotion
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
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}
open BandTransfer ReverseTransfer LogBounds DirectTransfer
variable {l₀ : ι → Fin k → ℝ} {f₀ : ι → Fin k → Field N}
    {v₀ p₀ : ι → Fin k → X B} {ℓ : ι → ℝ}
    {F₀ : ι → Frame B m} {M₀ : ι → MatrixR m} {Ξ₀ : ι → Fin k → E m}
variable {d x' : Fin k → E k} {d₀ x₀ : ι → Fin k → E k} {l : Fin k → ℝ}
variable {g₀ : ι → Fin k → Field N}

open FrameMatch
variable {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling} {n₁ m₁ : ι → ℕ}
  {P₃ : Feet N 1} {k₁ : ι → Cluster.Levels k}

lemma gap (ht : h < 1/8) (hS : h^9 < S)
    (R : CenterRank.Selected ν₀ Y₀ L₁ ψ h n m (CenterRank.box h))
    (hc : ∀ σ, |L₁ h n m σ| ≤ h^10)
    (hp : Protected β U ν₀ (CenterRank.single Y₀) S h (h^(10:ℝ)))
    (hm : WMode B.d U β.field (density N) h μ f) (hl : |μ| < 2*h^9) : |μ| ≤ h^9/4 := by
  obtain ⟨a,u,hu,ha⟩ := hp _ _ hm (by linarith)
  norm_cast at ha
  have hh := R.cc.valid.hp
  have h₁ : 8*h^10 < h^9 := by linarith only [mul_lt_mul_of_pos_right ht (pow_pos hh 9)]
  have h₂ : 8*h^9 < h^8 := by linarith only [mul_lt_mul_of_pos_right ht (pow_pos hh 8)]
  have he : |a| ≤ h^8 := by
    linarith [abs_sub_abs_le_abs_sub a μ,pow_pos hh 9]
  obtain ⟨σ,rfl⟩ := R.hit hu he
  linarith [hc σ,abs_sub_abs_le_abs_sub μ (L₁ h n m σ),
    abs_sub_comm μ (L₁ h n m σ)]

theorem Source.wide (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hc : CentersAt R Y₀ L₁ n₁ m₁ k) :
    ∀ᶠ i in R.l, Wide β U (density N) (R.h i) (radius R 9 i) k := by
  obtain ⟨S,H,F⟩ := G.data
  have hw := (G.window hc H.pos).1
  have he := (F.compare (by norm_num) hw).counts
  filter_upwards [he,hc,R.down.eventually (CenterRank.selected G.hv G.model G.waves G.sep),
    R.down.eventually (MeanWindow.centered G.hv G.model G.waves 10),H.protect R 10,hw,
    R.zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))]
    with i hi hc' hr hj hp hw ht
  rw [radius,show R.h i^(9:ℝ) = R.h i^9 by norm_cast]
  refine ⟨hi,fun μ f hf => or_iff_not_imp_right.mpr fun hl => ?_⟩
  exact gap ht hw.2.1 (hr _ _ hc'.1) (hj _ _ hc'.1).2 hp hf (lt_of_not_ge hl)

end Corner.CenterMotion
