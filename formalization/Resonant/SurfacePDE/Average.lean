module
public import Resonant.SurfacePDE.Pull

@[expose] public noncomputable section
namespace Corner.SurfacePDE
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TauCeti TauCeti.PDE
open Flatten (Endo asMatrix op_matrix euclid metric near_bounds)
open Elliptic (Mat Form)
open SurfaceSpec (DataSet μ)
open SurfaceLift (bump Chain Couple)
open Locality (band strip strip_compact strip_sub strip_domain band_sub band_open)
variable {T₀ : Collar B.d} {s : DataSet B a V ρ} {u₀ : Space B.hd}
variable (Z : Zone B T₀ χ)

open SliceForm (patch patch_open patch_reg partial_cont)

attribute [local instance] Measure.Subtype.measureSpace

lemma integrate_reg {F : E N × ℝ → ℝ} {k : ℕ}
    (hr : ∀ s ∈ (Icc (-r) r), ContDiffAt ℝ k F (y,s)) :
    ContDiffAt ℝ k (fun z => ∫ s in (Icc (-r) r), F (z,s)) y := by
  let W := {p | ContDiffAt ℝ k F p}
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ k F z from hz).eventually (by simp)
  have hx : ({y} : Set (E N)) ×ˢ (Icc (-r) r) ⊆ W := by
    rintro ⟨_,s⟩ ⟨rfl,hs⟩
    exact hr s hs
  obtain ⟨U,V,hu,_,hy,hv,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hx
  have hi : Integrable (fun _ : Icc (-r) r => (1:ℝ)) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      (show IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-r) r) volume from
        continuous_const.integrableOn_Icc)
  have hf : ContDiffOn ℝ k F W := fun z hz =>
    (show ContDiffAt ℝ k F z from hz).contDiffWithinAt
  have hm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := k) (U := U)
    hi continuous_subtype_val ho hf (fun _ hz s => he ⟨hz,hv s.2⟩)
  apply ContDiffOn.contDiffAt (s := U) _ (hu.mem_nhds (hy rfl))
  apply hm.congr
  intro x _
  simp only [← integral_subtype measurableSet_Icc,one_smul]

lemma integrated {F : E N → Line} (hF : ∀ t ∈ Icc (-r) r, ContDiffAt ℝ 1 (Function.uncurry F) (y,t)) (e : E N) :
    ⟪tang d y (fun z => ∫ r in (Icc (-r) r), F z r),e⟫ =
      ∫ r in (Icc (-r) r), ⟪tang d y (fun z => F z r),e⟫ := by
  have hi : Integrable (fun _ : Icc (-r) r => (1:ℝ)) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      (show IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-r) r) volume from
        continuous_const.integrableOn_Icc)
  have hx : ∀ r : Icc (-r) r, (y,r.val) ∈ patch F := fun s => hF _ s.2
  have hf := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hi continuous_subtype_val
    (patch_open F) (patch_reg F) hx
  have hc := TauCeti.integrable_smul_of_continuousOn hi continuous_subtype_val (partial_cont F) hx
  have he := DFunLike.congr_fun hf.fderiv (Corner.project d y e)
  simp only [Function.uncurry] at he
  rw [ContinuousLinearMap.integral_apply hc] at he
  simp only [← integral_subtype measurableSet_Icc,tang_inner]
  simpa only [one_smul] using he


def average (d : Data N) (r : ℝ) (g : Field N) (y : E N) :=
  ∫ t in Icc (-r) r, traceAt d t g y

lemma avg_c2 (hd : Geometry d) (hD : Label d D) (hg : ContDiff ℝ 2 g) (r : ℝ) :
    C2 D (average d r g) := by
  intro y hy
  apply integrate_reg (F := fun z => g (d.atR z.1 z.2)) (r := r) (k := 2)
  intro t _
  exact hg.contDiffAt.comp _ ((RefBuild.atR_smooth hd (hD.1 hy) t).of_le (by simp))

lemma avg_grad (hd : Geometry d) (hy : y ∈ d.surface) (hg : ContDiff ℝ 2 g) (r : ℝ)
    (e : E N) :
    ⟪grad d (average d r g) y,e⟫ =
      ∫ t in Icc (-r) r, ⟪grad d (traceAt d t g) y,e⟫ := by
  refine integrated (F := fun z t => g (d.atR z t)) ?_ e
  intro t _
  exact (hg.of_le (by decide : (1:ℕ∞ω) ≤ 2)).contDiffAt.comp _
    ((RefBuild.atR_smooth hd hy t).of_le (by simp))

lemma avg_smooth (hd : Geometry d) (hD : Label d D)
    (hg : Smooth (strip d D r) g) : Smooth D (average d r g) := by
  intro y hy
  rw [contDiffAt_infty]
  intro k
  apply integrate_reg (F := fun z => g (d.atR z.1 z.2)) (r := r) (k := k)
  intro t ht
  exact ((hg _ ⟨y,hy,t,ht,rfl⟩).of_le (m := k) (by simp)).comp
    (f := fun z : E N × ℝ => d.atR z.1 z.2) (y,t)
    ((RefBuild.atR_smooth hd (hD.1 hy) t).of_le (m := k) (by simp))

end Corner.SurfacePDE
