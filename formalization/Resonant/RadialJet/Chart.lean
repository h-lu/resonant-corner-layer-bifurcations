module
public import Resonant.RadialJet.Scalar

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

lemma on_chart (H : JetEnergy.Present β U c h I A₀) (hg : ContDiff ℝ ∞ Φ) :
    A₀.chart.G 0 - gradient Φ =ᶠ[𝓝 0]
      gradient (energyAt B U β.field c h A₀.chart - Φ) := by
  obtain ⟨_,_,_,_,_,_,r,hr,H⟩ := H
  filter_upwards [ball_mem_nhds (0:E k) hr] with x hx
  rw [mem_ball,dist_zero_right] at hx
  rw [gradient_sub (RayEnergy.smooth H hx) hg.contDiffAt,Pi.sub_apply]
  exact congrArg (· - gradient Φ x) (H.equation hx).2.2.2.2.1

lemma via_profile (H : JetEnergy.Present β U c h I A₀)
    (hn : n ≤ 3) (hε : 0 ≤ ε)
    (he : ∀ x : E k, ‖x‖ ≤ 1 →
      |physicalCoeff B.d U β.field c h A₀.chart x (n+1) -
        (if n = 3 then b*‖x‖^4 else 0)| ≤ ε) :
    ‖iteratedFDeriv ℝ n (A₀.chart.G 0 - radial b) 0‖ ≤ 4096 * (ε * (n+1).factorial) := by
  rw [← profile_grad,((on_chart H (smooth b)).iteratedFDeriv ℝ n).eq_of_nhds]
  refine estimate H.smooth (smooth b).contDiffAt (by omega) hε (fun x hx => ?_)
  simp only [along,show (n+1=4) ↔ (n=3) by simp]
  exact he x hx

lemma from_model {e : Fin k → Packet 1}
    (H : JetEnergy.Present β U (density N) h I A₀) (hn : n ≤ 3)
    (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (he : EnergyError ν₀ B.d U (CenterRank.single Y₀) β.field h e A₀.chart ε)
    (hm : ∀ x : E k, ‖x‖ ≤ 1 → ∀ J, ModelCoefficients ν₀ (CenterRank.single Y₀) h e x J →
      |J (n+1) - (if n = 3 then b*‖x‖^4 else 0)| ≤ s) :
    ‖iteratedFDeriv ℝ n (A₀.chart.G 0 - radial b) 0‖ ≤
      4096 * ((ε+s) * (n+1).factorial) := by
  refine via_profile H hn (by positivity) (fun x hx => ?_)
  obtain ⟨J,hJ,hb⟩ := he x hx
  exact (abs_sub_le _ (J (n+1)) _).trans (add_le_add (hb _ (by omega)) (hm x hx J hJ))

end Corner.RadialJet
