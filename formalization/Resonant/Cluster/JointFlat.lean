module
public import Resonant.Cluster.Joint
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

lemma real_amp_zero : realAmp (0:E k) = 0 := map_zero (amp k).up

namespace TraceAt
variable (H : TraceAt β a A₀ t b₀) (hb : 0 < b₀)
include H hb

lemma zero_rep :
    AtRep B (fun p => A₀.chart.z p.1 0 p.2)
      (fun t => (field B).re ((A₀.sys t).zC A₀.scale 0)) t := by
  have h := H.parts_re (ζ₀ := 0) (by rwa [norm_zero])
  refine ⟨h.1.comp t (f := fun t => (t,0)) (by fun_prop),fun x hx => ⟨?_,?_⟩⟩
  · exact (H.presented.real_spatial (ξ := 0) (by rwa [norm_zero]) hx).1.comp (t,x)
      (f := fun p : ℝ × E N => ((p.1,0),p.2)) (by fun_prop)
  · change (A₀.correction t (realAmp 0) x).re = _
    rw [real_amp_zero]
    exact (h.2 _ hx).2

lemma spatialD_smooth (hy : y ∈ B.d.closed) :
    ContDiffAt ℝ ∞ (spatialD A₀) (t,y) := by
  let g := fun p : (ℝ × E N) × E k => A₀.chart.z p.1.1 p.2 p.1.2
  have hg : ContDiffAt ℝ ∞ g ((t,y),0) :=
    (H.presented.real_spatial (ξ := 0) (by rwa [norm_zero]) hy).1.comp ((t,y),0)
      (f := fun p : (ℝ × E N) × E k => ((p.1.1,p.2),p.1.2)) (by fun_prop)
  exact hg.fderiv (g := fun _ => 0) (m := ∞) contDiffAt_const (by simp)

lemma amplitude_eq (hy : y ∈ B.d.closed) (v : E k) :
    spatialD A₀ (t,y) v = dz (A₀.sys t) A₀.scale (realAmp v) ⟨y,hy⟩ := by
  let L : X B →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨y,hy⟩
  let g := fun ζ => (field B).re ((A₀.sys t).zC A₀.scale ζ)
  have hg : DifferentiableAt ℝ g 0 :=
    (field B).re.differentiableAt.comp _ (((H.presented.valid 0 (by rwa [norm_zero])).correction.restrict_scalars ℝ).differentiableAt (by simp))
  have ht : HasFDerivAt g (fderiv ℝ g 0) ((amp k).up 0) := by rw [map_zero]; exact hg.hasFDerivAt
  have he : (fun z => A₀.chart.z t z y) =ᶠ[𝓝 (0:E k)] (L ∘ g ∘ (amp k).up) := by
    filter_upwards [ball_mem_nhds (0:E k) hb] with x hx
    have hz : ‖realAmp x‖ < b₀ := by rw [norm_realAmp]; exact mem_ball_zero_iff.mp hx
    exact (H.presented.rep _ hz).rep.re ⟨y,hy⟩
  exact DFunLike.congr_fun ((L.hasFDerivAt.comp _ (ht.comp _ (amp k).up.hasFDerivAt)).congr_of_eventuallyEq
    he).fderiv v

lemma derivative_rep (v : E k) :
    AtRep B (fun p => spatialD A₀ p v)
      (fun t => dz (A₀.sys t) A₀.scale (realAmp v)) t := by
  have hg := (H.parts_re (ζ₀ := 0) (by rwa [norm_zero])).1
  exact ⟨(hg.fderiv (g := fun _ => 0) (m := ∞) contDiffAt_const (by simp)).clm_apply
    (contDiffAt_const (c := realAmp v)),fun _ hy =>
    ⟨(H.spatialD_smooth hb hy).clm_apply contDiffAt_const,H.amplitude_eq hb hy v⟩⟩
end TraceAt


end Corner.Cluster
