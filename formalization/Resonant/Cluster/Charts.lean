module
public import Resonant.Cluster.Analytic
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}

structure ChartData (B : Base N) (k : ℕ) where
  sys : ℝ → System B k
  scale : ℝ
  basis : ℝ → Fin k → Field N
  correction : ℝ → ComplexAmp k → E N → ℂ

namespace ChartData
variable (A₀ : ChartData B k)

def graphC : ComplexGraph N k :=
  ⟨A₀.correction,fun t => (A₀.sys t).GC A₀.scale⟩

def chart : ClusterChart N k :=
  ⟨A₀.basis,fun t ξ x => (A₀.correction t (realAmp ξ) x).re,
    fun t => (A₀.sys t).GR A₀.scale⟩

structure Presented (t R : ℝ) : Prop where
  output : ∀ ζ, ‖ζ‖ < R → ContDiffAt ℝ ∞ (Function.uncurry A₀.graphC.G) (t,ζ)
  valid : ∀ ζ, ‖ζ‖ < R → (A₀.sys t).Good A₀.scale ζ
  rep : ∀ ζ, ‖ζ‖ < R → RealizedC B (A₀.correction t ζ) ((A₀.sys t).zC A₀.scale ζ)
  joint : ∀ ζ, ‖ζ‖ < R → ∀ y ∈ B.d.closed, ContDiffAt ℝ ∞
    (fun p : (ℝ × ComplexAmp k) × E N => A₀.correction p.1.1 p.1.2 p.2) ((t,ζ),y)
  real : ∀ ξ, ‖ξ‖ < R → (A₀.sys t).RealAt A₀.scale ξ

variable {A₀} {R : ℝ}
namespace Presented
variable (H : A₀.Presented t R)
include H

lemma analytic (hζ : ‖ζ‖ < R) (hy : y ∈ B.d.closed) :
    ContDiffAt ℂ ω (fun η => A₀.correction t η y) ζ := by
  let L : XC B →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ ⟨y,hy⟩
  apply (L.contDiff.contDiffAt.comp ζ (H.valid _ hζ).correction).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hζ)] with η hη
  exact (H.rep η hη).rep ⟨y,hy⟩

lemma real_joint (hx : ‖ξ‖ < R) :
    ContDiffAt ℝ ∞ (Function.uncurry A₀.chart.G) (t,ξ) :=
  (amp k).re.contDiff.contDiffAt.comp (t,ξ)
    ((H.output (realAmp ξ) (by rwa [norm_realAmp])).comp (t,ξ)
      (f := fun p : ℝ × E k => (p.1,(amp k).up p.2))
      (contDiffAt_fst.prodMk ((amp k).up.contDiff.contDiffAt.comp _ contDiffAt_snd)))

lemma real_spatial (hx : ‖ξ‖ < R) (hy : y ∈ B.d.closed) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × E k) × E N => A₀.chart.z p.1.1 p.1.2 p.2) ((t,ξ),y) ∧
      AnalyticAt ℝ (fun η => A₀.chart.z t η y) ξ := by
  have hh : ‖realAmp ξ‖ < R := by rwa [norm_realAmp]
  refine ⟨Complex.reCLM.contDiff.contDiffAt.comp ((t,ξ),y)
      ((H.joint _ hh _ hy).comp ((t,ξ),y)
        (f := fun p : (ℝ × E k) × E N => ((p.1.1,(amp k).up p.1.2),p.2)) ?_),?_⟩
  · exact (contDiffAt_fst.fst.prodMk ((amp k).up.contDiff.contDiffAt.comp _ contDiffAt_fst.snd)).prodMk
      contDiffAt_snd
  · exact (Complex.reCLM.contDiff.contDiffAt.comp ξ
      (((H.analytic hh hy).restrict_scalars ℝ).comp ξ (f := (amp k).up)
        (amp k).up.contDiff.contDiffAt)).analyticAt
end Presented
end ChartData


end Corner.Cluster
