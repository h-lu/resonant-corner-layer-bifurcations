module
public import Resonant.Prescription.Factor
public import Resonant.Variation.Cauchy

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


open Variation
open scoped Real
attribute [local instance] Measure.Subtype.measureSpace
variable {F : ℝ → ℂ → ℂ}

/-- Pointwise smoothness along one contour suffices, including at the two
time endpoints. Each derivative order has its own open neighborhood. -/
lemma integralAt (G : ℝ × ℂ → ℂ) (ρ : ℝ)
    (hg : ∀ y ∈ angles, ContDiffAt ℝ ∞ G (t,point ρ y)) :
    ContDiffAt ℝ ∞ (fun u => ∫ y in angles, G (u,point ρ y)) t := by
  apply contDiffAt_infty.mpr
  intro k
  let W := {z | ContDiffAt ℝ k G z}
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ k G z from hz).eventually (by simp)
  have hK : IsCompact (point ρ '' angles) := isCompact_Icc.image (point_cont ρ)
  have hsub : ({t} : Set ℝ) ×ˢ (point ρ '' angles) ⊆ W := by
    rintro ⟨_,_⟩ ⟨rfl,y,hy,rfl⟩
    exact (hg y hy).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
  obtain ⟨I,J,hi,_,ht,hJ,h⟩ := generalized_tube_lemma isCompact_singleton hK ho hsub
  have hi' : Integrable (fun _ : Icc (0:ℝ) (2*π) => (1:ℝ)) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      (show IntegrableOn (fun _ : ℝ => (1:ℝ)) angles volume from continuous_const.integrableOn_Icc)
  have hg' : ContDiffOn ℝ k G W := fun z hz =>
    (show ContDiffAt ℝ k G z from hz).contDiffWithinAt
  have hm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := k) (U := I)
    hi' ((point_cont ρ).comp (continuous_subtype_val (p := fun x => x ∈ Icc (0:ℝ) (2*π)))) ho hg'
    (fun _ hx z => h ⟨hx,hJ (mem_image_of_mem _ z.2)⟩)
  apply ContDiffOn.contDiffAt (s := I) _ (hi.mem_nhds (ht rfl))
  apply hm.congr
  intro x _
  rw [← integral_subtype measurableSet_Icc]
  simp only [one_smul,Function.comp_apply]

def mid (R : ℝ) (F : ℝ → ℂ → ℂ) (m : Line) (t : ℝ) : ℝ :=
  (2 * contour (3*R/4) (fun z => z*F t z) (-(m t : ℂ))).re

lemma room (hm : |m t| < R^2/2) :
    ‖-(m t : ℂ)‖ < (3*R/4)^2 := by
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [sq_nonneg R]

lemma mid_smooth (hR : 0 < R) (hm : |m t| < R^2/2) (ht : ContDiffAt ℝ ∞ m t)
    (hg : ∀ z : ℂ, ‖z‖ < R → ContDiffAt ℝ ∞ (Function.uncurry F) (t,z)) :
    ContDiffAt ℝ ∞ (mid R F m) t := by
  let G : ℝ × ℂ → ℂ := fun z => z.2 * (z.2^2 - -(m z.1 : ℂ))⁻¹ * (z.2*F z.1 z.2)
  have hp : 0 < 3*R/4 := by positivity
  have hd : ∀ y ∈ angles, ContDiffAt ℝ ∞ G (t,point (3*R/4) y) := by
    intro y _
    have hf := hg (point (3*R/4) y) (by rw [point_norm hp]; linarith)
    have ha : ContDiffAt ℝ ∞ (fun z : ℝ × ℂ => (m z.1 : ℂ)) (t,point (3*R/4) y) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ (ht.comp _ contDiffAt_fst)
    exact (contDiffAt_snd.mul (((contDiffAt_snd.pow 2).sub ha.neg).inv
      (den_ne hp (room hm) y))).mul (contDiffAt_snd.mul hf)
  exact Complex.reCLM.contDiff.contDiffAt.comp _
    (contDiffAt_const.mul (contDiffAt_const.mul (integralAt G _ hd)))


lemma strip_factor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (z : ℂ) :
    dslope (fun w => w*f w) 0 z = f z := by
  by_cases hz : z = 0
  · rw [hz,dslope_same]
    simpa only [one_mul,zero_mul,add_zero] using!
      ((hasDerivAt_id' (0:ℂ)).mul hf.differentiableAt.hasDerivAt).deriv
  rw [dslope_of_ne _ hz,slope_def_field,sub_zero,zero_mul,sub_zero,mul_div_cancel_left₀ _ hz]

lemma mid_pair (hR : 0 < R) (hm : |m t| < R^2/2) (hd : DiskAt F m t R)
    {u : ℂ} (hu : u^2 = -(m t : ℂ)) :
    mid R F m t = ((F t u + F t (-u))/2).re := by
  have ha : AnalyticOnNhd ℂ (fun z => z * F t z) (closedBall 0 (3*R/4)) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact analyticAt_id.mul (hd.2.2 _ (hz.trans_lt (by linarith))).1
  have hz := (hd.2.2 0 (by simpa using hR)).1
  rw [mid,contour_eq (by positivity) (room hm) ha (by simp),oddQ,← hu,
    descend_sq (paired_even _),paired,strip_factor hz,strip_factor hz]
  congr 1
  ring

end Corner.Prescription
