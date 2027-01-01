module
public import Resonant.Cluster.Controlled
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
open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ P Q₀ : ℝ} {e₀ : ι → ℝ → Fin k → Field N} {Z₀ : ι → ℝ → ComplexAmp k → E N → ℂ}
    {Y₀ : ι → ChartData B k}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {v₀ : ι → E N}
    {f₀ : ι → Y → X B} {g₀ : ι → Y × E N → ℝ}
    {A₀ : ChartData B k} {ζ₀ : ComplexAmp k} {b₀ : ℝ}

def AtRep (B : Base N) (F : Y × E N → ℝ) (u : Y → X B) (y : Y) :=
  ContDiffAt ℝ ∞ u y ∧ ∀ x, ∀ hx : x ∈ B.d.closed,
    ContDiffAt ℝ ∞ F (y,x) ∧ F (y,x) = u y ⟨x,hx⟩

lemma joint_at (hf : Fields R θ flat n n f₀) (hy : ∀ᶠ i in R.l, v₀ i ∈ B.d.closed)
    (h : ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (θ i), AtRep B (g₀ i) (f₀ i) t) :
    Path R (fun i => (θ i,v₀ i)) flat n g₀ := by
  let S := fun i => interior {t | AtRep B (g₀ i) (f₀ i) t}
  apply hf.joint (S := S) le_rfl _ (Eventually.of_forall fun _ _ ht => interior_subset ht)
  exact (hy.and h).mono fun _ hi => ⟨isOpen_interior.uniqueDiffOn,
    mem_interior_iff_mem_nhds.mpr hi.2,hi.1⟩

def spatialC (A : ChartData B k) (p : (ℝ × ComplexAmp k) × E N) :=
  A.correction p.1.1 p.1.2 p.2
def spatialR (A : ChartData B k) (p : (ℝ × E k) × E N) :=
  A.chart.z p.1.1 p.1.2 p.2
def spatialD (A : ChartData B k) (p : ℝ × E N) :=
  fderiv ℝ (fun ξ => A.chart.z p.1 ξ p.2) 0

namespace TraceAt
variable (H : TraceAt β a A₀ t b₀)
include H

lemma column (l : Fin k) :
    AtRep B (fun p => A₀.basis p.1 l p.2) (fun t => (A₀.sys t).frame (axis l)) t :=
  ⟨H.frame.clm_apply contDiffAt_const,fun x hx => ⟨H.basis.joint l x hx,H.basis.rep l ⟨x,hx⟩⟩⟩

lemma parts_re (hz : ‖ζ₀‖ < b₀) :
    AtRep B (fun p => (spatialC A₀ p).re)
      (fun z => (field B).re (correctAt A₀.sys A₀.scale z)) (t,ζ₀) :=
  ⟨(field B).re.contDiff.contDiffAt.comp _ (H.reg _ hz),
    fun x hx => ⟨Complex.reCLM.contDiff.contDiffAt.comp _ (H.presented.joint _ hz _ hx),
      (H.presented.rep _ hz).rep.re ⟨x,hx⟩⟩⟩

lemma parts_im (hz : ‖ζ₀‖ < b₀) :
    AtRep B (fun p => (spatialC A₀ p).im)
      (fun z => (field B).im (correctAt A₀.sys A₀.scale z)) (t,ζ₀) :=
  ⟨(field B).im.contDiff.contDiffAt.comp _ (H.reg _ hz),
    fun x hx => ⟨Complex.imCLM.contDiff.contDiffAt.comp _ (H.presented.joint _ hz _ hx),
      (H.presented.rep _ hz).rep.im ⟨x,hx⟩⟩⟩
end TraceAt


end Corner.Cluster
