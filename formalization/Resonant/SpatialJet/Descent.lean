module
public import Resonant.SpatialJet.Cubic

@[expose] public noncomputable section
namespace Corner.SpatialJet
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
open RadialJet
variable {W₁ : ℝ → E k → E k} {z₁ z₂ : ℝ × E k} {d₁ d₂ : ℝ}
  {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] {f₅ : Y₁ → Y₂} {O : Set Y₁}
  {z₃ z₄ : Y₁}
variable {F₁ : ι → E k → E k}

lemma descend (hs : ∀ x : E k, ‖x‖ ≤ r → ContDiffAt ℝ ∞ F x)
    (hf : ∀ n ≤ 2, ‖iteratedFDeriv ℝ n F 0‖ ≤ a)
    (hc : ∀ x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ 3 F x‖ ≤ ε)
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (hr : r ≤ 1) (hx : ‖ξ‖ ≤ r) :
    ‖F ξ‖ ≤ 3*a + ε*‖ξ‖^3 ∧ ‖fderiv ℝ F ξ‖ ≤ 2*a + ε*‖ξ‖^2 ∧
      ‖iteratedFDeriv ℝ 2 F ξ‖ ≤ a + ε*‖ξ‖ := by
  have h₂ (x : E k) (hy : ‖x‖ ≤ r) : ‖iteratedFDeriv ℝ 2 F x‖ ≤ a + ε*‖x‖ :=
    (gain (n := 2) hs (fun z hz => hc z (hz.trans hy)) hy).trans
      (add_le_add_left (hf _ le_rfl) _)
  have h₁ (x : E k) (hy : ‖x‖ ≤ r) : ‖iteratedFDeriv ℝ 1 F x‖ ≤ 2*a + ε*‖x‖^2 := by
    refine (gain (n := 1) (a := a + ε*‖x‖) hs (fun z hz =>
      (h₂ z (hz.trans hy)).trans (by gcongr)) hy).trans ?_
    linarith [hf 1 (by decide),mul_le_of_le_one_right ha (hy.trans hr)]
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),← norm_iteratedFDeriv_one]
  refine ⟨?_,h₁ ξ hx,h₂ ξ hx⟩
  refine (gain (n := 0) (a := 2*a + ε*‖ξ‖^2) hs (fun z hz =>
    (h₁ z (hz.trans hx)).trans (by gcongr)) hx).trans ?_
  linarith [hf 0 (by decide),mul_le_of_le_one_right ha (hx.trans hr)]

def Close (F : E k → E k) (r a ε : ℝ) :=
  ∀ x, ‖x‖ ≤ r →
    ‖F x‖ ≤ 3*a + ε*‖x‖^3 ∧ ‖fderiv ℝ F x‖ ≤ 2*a + ε*‖x‖^2 ∧
      ‖iteratedFDeriv ℝ 2 F x‖ ≤ a + ε*‖x‖

theorem close (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (hF : Comparable R F₁)
    (h : Origin R A₁ F₁) :
    ∀ᶠ T : ℝ in atTop, ∀ ε > (0:ℝ), ∀ K : ℝ, ∀ᶠ i in R.l,
      Close ((A₁ i).chart.G 0 - F₁ i) (R.h i ^ T) (R.h i ^ K) ε := by
  filter_upwards [cubic D hF h,eventually_ge_atTop L,eventually_ge_atTop (0:ℝ)]
    with T hc hl ht ε hε K
  filter_upwards [hc ε hε,h.flat 0 (by decide) K,h.flat 1 (by decide) K,h.flat 2 le_rfl K,
    chart D,R.scale] with i hi h₀ h₁ h₂ hd hs x hx
  refine descend (fun y hy => (hd.slice (t := 0) (by rw [abs_zero]; exact Real.rpow_nonneg hs.1.le _)
    (hy.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hl))).sub (hF.smooth i).contDiffAt)
    (fun n hn => ?_) hi (Real.rpow_nonneg hs.1.le _) hε.le
    (Real.rpow_le_one hs.1.le hs.2 ht) hx
  interval_cases n <;> assumption

end Corner.SpatialJet
