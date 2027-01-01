module
public import Resonant.Cluster.RealChart
public import Resonant.Cluster.Tangent
public import Resonant.Holo.Graph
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

lemma ChartData.jet (hh : ∀ᶠ u in 𝓝 t, A₀.Presented u R) :
    AnalyticJets B.d A₀.graphC t R := by
  obtain ⟨S,he,ho,ht⟩ := _root_.mem_nhds_iff.mp hh
  refine Holo.analytic_jets (unique_closed B) ho ht ?_
  intro u hu ζ hζ
  have H : A₀.Presented u R := he hu
  exact ⟨H.output _ hζ,(H.valid _ hζ).out.differentiableAt (by simp),fun y hy =>
    ⟨H.joint _ hζ _ hy,(H.analytic hζ hy).differentiableAt (by simp)⟩⟩

lemma AtChart.complexSlice (H : AtChart β U c h u p I T D a s A₀ t R)
    (hR : 0 < R') (hR' : 2*R' ≤ R) (hh : ∀ᶠ u in 𝓝 t, A₀.Presented u R) :
    ComplexSlice B.d U β.field c h t R' A₀.chart A₀.graphC := by
  have hJ := ChartData.jet hh
  refine ⟨?_,?_,?_⟩
  · intro j l
    obtain ⟨J,hJ'⟩ := hJ j l
    exact ⟨J,fun _ hx => hJ' _ (hx.trans_le hR')⟩
  · intro ξ hx
    have hr : ‖ξ‖ < R := by linarith
    have he := H.presented.real ξ hr
    refine ⟨he.matrix,?_⟩
    have hz := (H.presented.rep (realAmp ξ) (by rwa [norm_realAmp])).rep
    intro y hy
    have ha := hz ⟨y,hy⟩
    have hb := hz.re ⟨y,hy⟩
    rw [he.z_eq,up_apply] at ha
    exact ha.trans (congrArg Complex.ofReal hb.symm)
  · intro ζ hζ
    have hr := hζ.trans_le hR'
    exact ⟨H.data.complexEquation (H.presented.valid _ hr) H.basis
      (H.presented.rep _ hr) rfl,H.presented.output _ hr,H.presented.joint _ hr⟩


end Corner.Cluster
