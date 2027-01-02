module
public import Resonant.RadialJet.Chart

@[expose] public noncomputable section
namespace Corner.RadialJet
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

lemma coefficients (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hc : CentersAt R Y₀ L₁ n₁ (fun _ => 0) k)
    (h₃ : CubicDecay.Third ν₀ Y₀ L₁)
    (j : ℕ) (hn : n ≤ 2) :
    ∀ᶠ i in R.l, ∀ e : Fin k → Packet 1, MFrame ν₀ (single Y₀) (R.h i) (CenterRank.box (R.h i)) e →
      ∀ x : E k, ‖x‖ ≤ 1 → ∀ J, ModelCoefficients ν₀ (single Y₀) (R.h i) e x J →
        |J (n+1)| ≤ R.h i ^ j := by
  filter_upwards [R.pos,hc,R.down.eventually (h₃ j),
    R.down.eventually (MeanWindow.centered G.hv G.model G.waves j),
    R.down.eventually (selected G.hv G.model G.waves G.sep)]
    with i hp hi ht hu hs e he x hx J hJ
  have h₂ := CenterBlocks.quadratic (hs _ _ hi.1) he (hu _ _ hi.1).2 x
  interval_cases n
  · rw [hJ.2.1,abs_zero]
    positivity
  · rw [hJ.2.2.1,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hx' : ‖x‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    linarith [mul_le_of_le_one_right (show 0 ≤ R.h i ^ j by positivity) hx',abs_nonneg
      (packetForm ν₀ (single Y₀) (R.h i) (packetSum e x) (packetSum e x))]
  · simpa only [Real.rpow_natCast] using ht _ hi.1 he x hx J hJ

lemma lower (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hc : CentersAt R Y₀ L₁ n₁ (fun _ => 0) k)
    (h₃ : CubicDecay.Third ν₀ Y₀ L₁)
    (b : ℝ) (hn : n ≤ 2) :
    Cost R true (fun i => iteratedFDeriv ℝ n ((A₁ i).chart.G 0 - radial b) 0) := by
  intro K
  obtain ⟨j,hj⟩ := exists_nat_gt K
  filter_upwards [D.static.1.present,D.energy G j,D.align.basis,R.pos,coefficients G hc h₃ j hn,
    R.down.eventually (CubicDecay.absorb (8192 * (n+1).factorial) hj)] with i hi he hf hp ho h'
  rw [Real.rpow_natCast] at he
  have hm := from_model (n := n) (b := b) hi (by omega) (by positivity) (s := R.h i ^ j)
    (by positivity) he.1 (fun x hx J hJ => by
      rw [ite_eq_right (by omega : n ≠ 3),sub_zero]
      exact ho _ hf x hx J hJ)
  refine hm.trans (le_trans ?_ h')
  exact le_of_eq (by ring)

end Corner.RadialJet
