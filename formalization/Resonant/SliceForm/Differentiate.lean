module
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
public import Resonant.SliceForm.Trace

@[expose] public noncomputable section
namespace Corner.SliceForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}

def patch (F : E N → Line) := {p | ContDiffAt ℝ 1 (Function.uncurry F) p}

lemma patch_open (F : E N → Line) : IsOpen (patch F) :=
  isOpen_iff_mem_nhds.mpr fun _ hz => (show ContDiffAt ℝ 1 (Function.uncurry F) _ from hz).eventually
    (by simp)

lemma patch_reg (F : E N → Line) : ContDiffOn ℝ 1 (Function.uncurry F) (patch F) :=
  fun _ hz => (show ContDiffAt ℝ 1 (Function.uncurry F) _ from hz).contDiffWithinAt

lemma partial_cont (F : E N → Line) :
    ContinuousOn (fun p : E N × ℝ => fderiv ℝ (fun z => F z p.2) p.1) (patch F) :=
  (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (F := Function.uncurry F)
    (by simpa only [zero_add] using patch_reg F) (patch_open F)).continuousOn

lemma Along.cont (hF : Along d y F) :
    ContinuousOn (fun r => tang d y (fun z => F z r)) (window d) := by
  have ht : ContinuousOn (fun r => gradient (fun z => F z r) y) (window d) :=
    (InnerProductSpace.toDual ℝ (E N)).symm.continuous.comp_continuousOn
      ((partial_cont F).comp (f := fun r => (y,r)) (continuousOn_const.prodMk continuousOn_id)
        (fun _ hr => hF _ hr))
  exact ht.sub ((continuousOn_const.inner (𝕜 := ℝ) ht).smul continuousOn_const)

lemma flat_cont (hd : Geometry d) (hy : y ∈ d.surface) (hu : ClassicalField d u) :
    ContinuousOn (flat d y u) (window d) := (along_trace hd hy hu).cont

attribute [local instance] Measure.Subtype.measureSpace

lemma Along.integral (hF : Along d y F) (e : E N) :
    ⟪tang d y (fun z => ∫ r in window d, F z r),e⟫ =
      ∫ r in window d, ⟪tang d y (fun z => F z r),e⟫ := by
  have hi : Integrable (fun _ : Icc (-d.r₀) d.r₀ => (1:ℝ)) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      (show IntegrableOn (fun _ : ℝ => (1:ℝ)) (window d) volume from
        continuous_const.integrableOn_Icc)
  have hx : ∀ r : Icc (-d.r₀) d.r₀, (y,r.val) ∈ patch F := fun r => hF _ r.2
  have hf := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hi continuous_subtype_val
    (patch_open F) (patch_reg F) hx
  have hc := TauCeti.integrable_smul_of_continuousOn hi continuous_subtype_val (partial_cont F) hx
  have he := DFunLike.congr_fun hf.fderiv (Corner.project d y e)
  simp only [Function.uncurry] at he
  rw [ContinuousLinearMap.integral_apply hc] at he
  simp only [window,← integral_subtype measurableSet_Icc,tang_inner]
  simpa only [one_smul] using he

lemma Along.zero (hF : Along d y F) (hd : Geometry d) (hy : y ∈ d.surface)
    (he : ∀ᶠ z in 𝓝 y, z ∈ d.surface → (∫ r in window d, F z r) = 0) (e : E N) :
    (∫ r in window d, ⟪tang d y (fun z => F z r),e⟫) = 0 := by
  have hi : ContDiffAt ℝ 1 (fun z => ∫ r in window d, F z r) y :=
    integrate_reg (k := 1) (d := d) (F := Function.uncurry F) hF
  have hm := tang_congr hd hy (hi.differentiableAt one_ne_zero)
    (differentiableAt_const (0:ℝ)) he
  rw [← hF.integral,hm,tang_inner,fderiv_const_apply]
  rfl


end Corner.SliceForm
