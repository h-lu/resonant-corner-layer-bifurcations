module
public import Resonant.LayerMatch.Capture

@[expose] public noncomputable section
namespace Corner.LayerMatch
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

def Included (B : Base N) (U : Family N) (β : Weight B) (A : ℝ) (M : ℕ)
    (θ H p T C₀ : ℝ) (C : ClusterChart N k) (off : ℕ) :=
  ∀ t : ℝ, |t| ≤ H ^ p →
    let h := timeH H t
    let S := Icc (-(H^9)) (H^9)
    ClusterSlice B.d U β.field (density N) H h t T C₀ S C ∧
    WCount B.d U β.field (density N) h (Iio 0 \ S) off ∧
    Captured B U A M θ h t (H^T) C

theorem included (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k)
    (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ C₀ : ℝ in atTop, ∀ M θ, Orders M θ → T+C₀ < m₀ M θ →
      ∀ A : ℝ, ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l,
        ∃ off, Included B U β A M θ (R.h i) p T C₀ (A₁ i).chart off := by
  filter_upwards [D.full G hc] with T ht
  filter_upwards [ht] with C₀ h₀ M θ ho hm A
  filter_upwards [h₀,eventually_gt_atTop (0:ℝ)] with p hh hp
  have hu := small G (boxes_small R hp) ho hm A
  filter_upwards [hh,boxes_iff.mp hu,R.pos] with i hi he h
  obtain ⟨off,hf⟩ := hi
  refine ⟨off,fun t ht' => ?_⟩
  have hs := hf t ht'
  have hh' : 0 < timeH (R.h i) t := by unfold timeH; positivity
  exact ⟨hs.1,hs.2,capture hh' hs.1 (he t ht')⟩

lemma solves {off : ℕ} (D : Included B U β A' M' θ H P T' J' C off) (ht : |t| ≤ H ^ P)
    (hx : ξ ∈ rootBall C t (H^T')) :
    let h := timeH H t
    let u := lift U h (C.w t ξ)
    Solves B.d h u ∧ LiftInertia B.d h u (fderiv ℝ (C.G t) ξ) off := by
  obtain ⟨hs,ho,_⟩ := D t ht
  obtain ⟨l,hl,he⟩ := hs.2.2.2
  rw [ho.unique hl]
  exact (he ξ hx.1).2 hx.2

end Corner.LayerMatch
