module
public import Resonant.Compression.Scaling
public import Resonant.Flatten.Metric

@[expose] public noncomputable section
namespace Corner.Compression
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
lemma jac_reg (hd : Geometry d) (hy : y ∈ d.surface) (t : ℝ) :
    ContDiffAt ℝ 2 (fun p : E N × ℝ => jac d p.1 p.2) (y,t) := by
  have hn := (Zoom.normal_inf hd hy).fderiv_right (m := 2) (by simp)
  have hr : ContDiffAt ℝ 2 (fun p : E N × ℝ => ContinuousLinearMap.id ℝ (E N) +
      p.2 • fderiv ℝ d.normal p.1) (y,t) :=
    contDiffAt_const.add (contDiffAt_snd.smul (hn.comp (f := Prod.fst) _ contDiffAt_fst))
  exact (Flatten.det_smooth N).contDiffAt.comp _ hr

lemma fiber_reg (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun p : E N × ℝ => fiber v d p.1 p.2) (y,s) := by
  have hp := hd.positive _ hy
  have hg := smooth_grad (k := ∞) ((hd.gap_smooth y hy.1).of_le (by simp))
  have hk : ContDiffAt ℝ ∞ d.κ y := hg.norm ℝ (norm_pos_iff.mp hp)
  have he := hk.comp (f := Prod.fst) (y,s) contDiffAt_fst
  exact (he.rpow_const_of_ne hp.ne').mul (hv.smooth.contDiffAt.comp _
    ((he.rpow_const_of_ne hp.ne').mul contDiffAt_snd))

lemma shape_reg (hv : Calibrated v) (hd : Geometry d) (hc : Cut χ d.r₀)
    (hy : y ∈ d.surface) (h t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : E N × ℝ => shape v d χ h p.1 p.2) (y,t) := by
  have hf := (fiber_reg hv hd hy (t/h)).comp (f := fun p : E N × ℝ => (p.1,p.2/h))
    (y,t) (contDiffAt_fst.prodMk (contDiffAt_snd.div_const h))
  exact ((hc.2.1.contDiffAt.comp (f := Prod.snd) (y,t) contDiffAt_snd).mul hf).div_const _

attribute [local instance] Measure.Subtype.measureSpace

lemma integrate_reg {F : E N × ℝ → ℝ} {k : ℕ}
    (hr : ∀ s ∈ window d, ContDiffAt ℝ k F (y,s)) :
    ContDiffAt ℝ k (fun z => ∫ s in window d, F (z,s)) y := by
  let W := {p | ContDiffAt ℝ k F p}
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ k F z from hz).eventually (by simp)
  have hx : ({y} : Set (E N)) ×ˢ window d ⊆ W := by
    rintro ⟨_,s⟩ ⟨rfl,hs⟩
    exact hr s hs
  obtain ⟨U,V,hu,_,hy,hv,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hx
  have hi : Integrable (fun _ : Icc (-d.r₀) d.r₀ => (1:ℝ)) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      (show IntegrableOn (fun _ : ℝ => (1:ℝ)) (window d) volume from
        continuous_const.integrableOn_Icc)
  have hf : ContDiffOn ℝ k F W := fun z hz =>
    (show ContDiffAt ℝ k F z from hz).contDiffWithinAt
  have hm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := k) (U := U)
    hi continuous_subtype_val ho hf (fun _ hz s => he ⟨hz,hv s.2⟩)
  apply ContDiffOn.contDiffAt (s := U) _ (hu.mem_nhds (hy rfl))
  apply hm.congr
  intro x _
  simp only [window,← integral_subtype measurableSet_Icc,one_smul]



lemma amount_reg (hv : Calibrated v) (hd : Geometry d) (hc : Cut χ d.r₀)
    (hy : y ∈ d.surface) (h : ℝ) :
    ContDiffAt ℝ ∞ (amount v d χ h) y := by
  apply contDiffAt_infty.mpr
  intro k
  exact integrate_reg (d := d) (F := fun p => shape v d χ h p.1 p.2 ^ 2)
    (fun t _ => ((shape_reg hv hd hc hy h t).pow 2).of_le (by simp))

lemma coeff_reg (hv : Calibrated v) (hd : Geometry d) (hc : Cut χ d.r₀)
    (hy : y ∈ d.surface) (h : ℝ) (hψ : ClassicalField d ψ) :
    ContDiffAt ℝ 2 (coeff v d χ h ψ) y := by
  obtain ⟨T⟩ := collar hd
  refine integrate_reg (d := d) (k := 2)
    (F := fun p => shape v d χ h p.1 p.2 * Real.sqrt (jac d p.1 p.2) *
      ψ (d.atR p.1 p.2)) ?_
  intro t ht
  have hx := (T.local_info _ (RefBuild.atR_mem hd hy (short T ht))).1
  have hf := (hψ.1 _ (subset_closure hx)).comp (y,t)
    ((RefBuild.atR_smooth hd hy t).of_le (by simp))
  exact (((shape_reg hv hd hc hy h t).of_le (by simp)).mul
    ((jac_reg hd hy t).sqrt (Tube.jac_pos hd T hy (short T ht)).ne')).mul hf

lemma compressed_reg (hv : Calibrated v) (hd : Geometry d) (hc : Cut χ d.r₀)
    (hy : y ∈ d.surface) (hh : 0 < h) (hψ : ClassicalField d ψ) :
    ContDiffAt ℝ 2 (compressed v d χ h ψ) y := by
  have he : compressed v d χ h ψ = fun y =>
      coeff v d χ h ψ y / Real.sqrt (amount v d χ h y) := funext fun _ => compressed_eq hc hh
  rw [he]
  have hp := amount_pos hv hd hc hh hy
  exact (coeff_reg hv hd hc hy h hψ).div
    (((amount_reg hv hd hc hy h).sqrt hp.ne').of_le (by simp)) (Real.sqrt_pos.mpr hp).ne'


end Corner.Compression
