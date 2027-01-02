module
public import Resonant.Cluster.Charts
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
variable {A₀ : ChartData B k} {R R' L L₀ : ℝ}

structure AtChart (β : Weight B) (U : Family N) (c : Line) (h : ℝ)
    (u p : X B) (I : Set ℝ) (T : Frame B k) (D : MatrixR k) (a s : ℝ)
    (A₀ : ChartData B k) (t R : ℝ) : Prop where
  data : AtSystem β U c h u p I T D a s (A₀.sys t)
  basis : BasisRep B T s (A₀.basis t)
  presented : A₀.Presented t R
  spatial : ∀ i, ∀ y ∈ B.d.closed, ContDiffAt ℝ ∞
    (fun p : ℝ × E N => A₀.basis p.1 i p.2) (t,y)
  narrow : ∀ ξ, ‖ξ‖ < R → Narrow β a ((A₀.sys t).wR A₀.scale ξ)

namespace AtChart
variable (H : AtChart β U c h u p I T D a s A₀ t R)
include H

lemma real_rep (hx : ‖ξ‖ < R) :
    Realizes B (A₀.chart.z t ξ) ((A₀.sys t).wR A₀.scale ξ - put T s ξ) := by
  have hz := (H.presented.rep (realAmp ξ) (by rwa [norm_realAmp])).rep.re
  have ht : (A₀.sys t).frame = put T s := by rw [H.data.eq]; rfl
  rw [← ht,← System.zR_eq]
  exact hz

lemma wave (hx : ‖ξ‖ < R) : ClassicalField B.d (A₀.chart.w t ξ) ∧
    Realizes B (A₀.chart.w t ξ) ((A₀.sys t).wR A₀.scale ξ) := by
  have hrep := (synth_rep H.basis.rep ξ).add (H.real_rep hx)
  rw [add_sub_cancel] at hrep
  exact ⟨plus_field (synth_field H.basis.classical ξ)
    (H.presented.rep (realAmp ξ) (by rwa [norm_realAmp])).real,hrep⟩

lemma graph (hx : ‖ξ‖ < R) :
    GraphAt β h u T s p ((A₀.sys t).wR A₀.scale) (A₀.chart.G t) ξ :=
  H.data.graph ((continuousAt_id.norm.eventually (gt_mem_nhds hx)).mono
    fun _ hy => H.presented.real _ hy)

lemma equation (hx : ‖ξ‖ < R) : ClusterEquation B.d U β.field c h t A₀.chart ξ := by
  have hg := H.graph hx
  have he := hg.near.self_of_nhds
  have hw := H.wave hx
  have hy := he.physical hg.pos H.data.reg H.data.base hw.1 hw.2
    (H.data.err.add (power_real hw.2 2))
  have ho := H.data.selected.gap.ortho
  have hz := H.presented.real ξ hx
  refine ⟨(H.presented.rep (realAmp ξ) (by rwa [norm_realAmp])).real,?_,?_,?_,?_,
    H.presented.real_joint hx,hz.out.analyticAt,fun _ hy' => H.presented.real_spatial hx hy'⟩
  · exact (coeffs_rep H.data.square H.data.nz H.basis.rep (H.real_rep hx)).trans
      (he.remove hg.unit ho)
  · exact fun y h => (hy ⟨y,subset_closure h⟩).trans
      ((synth_rep H.basis.rep _ ⟨y,subset_closure h⟩).symm)
  · exact ((coeffs_rep H.data.square H.data.nz H.basis.rep hy).trans
      (duality hg.unit ho _)).symm
  · exact hg.integral H.data.square H.data.reg H.data.base H.data.err
      ((continuousAt_id.norm.eventually (gt_mem_nhds hx)).mono fun _ hy' => H.wave hy')

lemma inertia (hx : ‖ξ‖ < R)
    (hm : WCount B.d U β.field c h (Iio 0 \ I) m) (hz : A₀.chart.G t ξ = 0) :
    Solves B.d h (lift U h (A₀.chart.w t ξ)) ∧
    LiftInertia B.d h (lift U h (A₀.chart.w t ξ)) (fderiv ℝ (A₀.chart.G t) ξ) m :=
  (H.graph hx).lift_inertia H.data.selected H.data.positive hm H.data.reg H.data.base
    (H.wave hx).1 (H.wave hx).2 H.data.err (H.narrow ξ hx) hz
end AtChart


end Corner.Cluster
