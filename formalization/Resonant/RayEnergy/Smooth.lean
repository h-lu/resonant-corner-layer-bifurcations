module
public import Resonant.Cluster.RealChart
public import Resonant.PacketMaps.Taylor

@[expose] public noncomputable section
namespace Corner.RayEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {R R' L L₀ : ℝ}


def energyAt (B : Base N) (U : Family N) (b : Field N) (c : Line) (h : ℝ)
    (C : ClusterChart N k) (ξ : E k) :=
  graphEnergy B.d U b c h (C.w 0 ξ)

variable (H : AtChart β U c h u p I T D a s A₀ 0 R)
include H

lemma represents (hx : ‖ξ‖ < R) :
    energyAt B U β.field c h A₀.chart ξ =
      Cluster.energy s p ((A₀.sys 0).wR A₀.scale ξ)
        (action β T s p ((A₀.sys 0).wR A₀.scale) (A₀.chart.G 0) ξ) := by
  have hg := H.graph hx
  have hw := H.wave hx
  exact integral_energy β H.data.square hw.2 H.data.err
    (action_real hg.pos H.data.reg H.data.base hw.1 hw.2 hg.acts)

lemma smooth (hx : ‖ξ‖ < R) :
    ContDiffAt ℝ ∞ (energyAt B U β.field c h A₀.chart) ξ := by
  have hf := (H.presented.real ξ hx).waveR.of_le (show (∞:ℕ∞ω) ≤ ω from le_top)
  have hg : ContDiffAt ℝ ∞ (A₀.chart.G 0) ξ :=
    (H.presented.real ξ hx).out.of_le le_top
  have ha := ((Cluster.image β T s).contDiff.contDiffAt.comp _ hg).sub
    ((contDiffAt_const (c := p)).add (hf.pow 2))
  have h₁ := ((pair B).contDiff.contDiffAt.comp ξ hf).clm_apply ha
  have h₂ := (pair B p).contDiff.contDiffAt.comp ξ hf
  have h₃ := ((pair B).contDiff.contDiffAt.comp ξ (hf.pow 2)).clm_apply hf
  apply ((contDiffAt_const (c := s^2)).mul
    (((h₁.div_const 2).add h₂).add (h₃.div_const 3))).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with η hη
  exact represents H hη

lemma slope (hx : ‖t • ξ‖ < R) :
    deriv (fun r : ℝ => energyAt B U β.field c h A₀.chart (r • ξ)) t =
      ⟪ξ,A₀.chart.G 0 (t • ξ)⟫ := by
  have hl : HasDerivAt (fun r : ℝ => r • ξ) ξ t := by simpa using (hasDerivAt_id' t).smul_const ξ
  have hg : A₀.chart.G 0 (t • ξ) =
      gradient (energyAt B U β.field c h A₀.chart) (t • ξ) := (H.equation hx).2.2.2.2.1
  rw [hg,real_inner_comm,inner_gradient_left]
  exact (((smooth H hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl).deriv

end Corner.RayEnergy
