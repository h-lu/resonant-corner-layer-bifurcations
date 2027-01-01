module
public import Resonant.Physical.Weak
public import TauCeti.Analysis.Sobolev.W1p.Basic

/-! Energy space on the physical domain and the unweighted value norm. -/
@[expose] public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N}

abbrev H (d : Data N) := Lp ℝ 2 (volume.restrict d.Ω)
abbrev Space (hd : Geometry d) := W1p volume hd.openSet 2
abbrev VectorH (d : Data N) := Lp (E N) 2 (volume.restrict d.Ω)

def J (hd : Geometry d) : Space hd →L[ℝ] H d := W1p.valueL
def G (hd : Geometry d) : Space hd →L[ℝ] VectorH d := W1p.gradientL

variable {hd : Geometry d} {U W : H d} {u : Space hd} {f : PhysicalJet N}

lemma J_val (u : Space hd) : J hd u = W1p.value u := W1p.valueL_apply u
lemma G_val (u : Space hd) : G hd u = W1p.gradient u := W1p.gradientL_apply u

lemma J_inj (hd : Geometry d) : Function.Injective (J hd) :=
  fun _ _ h => W1p.ext_value (by simpa only [J_val] using h)

def jet (u : Space hd) : PhysicalJet N := ⟨W1p.value u,W1p.gradient u⟩

def Represents (u : Space hd) (f : PhysicalJet N) : Prop :=
  ⇑(W1p.value u) =ᵐ[volume.restrict d.Ω] f.val ∧ ⇑(W1p.gradient u) =ᵐ[volume.restrict d.Ω] f.grad

lemma rep (u : Space hd) : Represents u (jet u) := ⟨EventuallyEq.rfl,EventuallyEq.rfl⟩

lemma Represents.sobolev (h : Represents u f) : SobolevOne d f := by
  refine (weak_iff hd).mpr ⟨(Lp.memLp _).ae_eq h.1,(Lp.memLp _).ae_eq h.2,?_⟩
  exact ((W1p.hasWeakFDerivOn u).congr_ae h.1).congr_ae_deriv
    (h.2.fun_comp (innerSL ℝ))

lemma represent (hd : Geometry d) (h : SobolevOne d f) : ∃ u : Space hd, Represents u f := by
  obtain ⟨hu,hg,hw⟩ := (weak_iff hd).mp h
  have hv : HasWeakFDerivOn volume hd.openSet (hu.toLp f.val)
      (fun x => innerSL ℝ (hg.toLp f.grad x)) :=
    (hw.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv (hg.coeFn_toLp.symm.fun_comp (innerSL ℝ))
  refine ⟨W1p.mk _ _ hv,?_⟩
  change ⇑(W1p.value (W1p.mk _ _ hv)) =ᵐ[volume.restrict d.Ω] f.val ∧
    ⇑(W1p.gradient (W1p.mk _ _ hv)) =ᵐ[volume.restrict d.Ω] f.grad
  rw [W1p.value_mk,W1p.gradient_mk]
  exact ⟨hu.coeFn_toLp,hg.coeFn_toLp⟩

lemma inner_ae {f g : Field N} (hf : ⇑U =ᵐ[volume.restrict d.Ω] f)
    (hg : ⇑W =ᵐ[volume.restrict d.Ω] g) : ⟪U,W⟫ = Pairing d f g := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf,hg] with x hx hy
  simp [hx,hy,mul_comm]

lemma norm_value {f : Field N} (hf : ⇑U =ᵐ[volume.restrict d.Ω] f) :
    norm₂ d f = ‖U‖ := by
  rw [norm₂,← inner_ae hf hf,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

lemma norm_delta {f g : Field N} (hf : ⇑U =ᵐ[volume.restrict d.Ω] f)
    (hg : ⇑W =ᵐ[volume.restrict d.Ω] g) : norm₂ d (f-g) = ‖U-W‖ :=
  norm_value (U := U-W) ((Lp.coeFn_sub U W).trans (hf.sub hg))

lemma norm_sq (u : Space hd) : ‖u‖^2 = ‖J hd u‖^2 + ‖G hd u‖^2 :=
  by rw [J_val,G_val,W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]

lemma Represents.norm (h : Represents u f) :
    ‖u‖^2 = ∫ x in d.Ω, f.val x ^ 2 + ‖f.grad x‖ ^ 2 := by
  have hs := h.sobolev
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← W1p.integral_value_sq_eq_norm_value_sq,← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    integral_add hs.1.integrable_sq hs.2.1.norm.integrable_sq]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [h.1] with x hx
    rw [hx]
  · refine integral_congr_ae ?_
    filter_upwards [h.2] with x hx
    rw [hx]

lemma mem_of_continuous {F : Type*} [NormedAddCommGroup F] {f : E N → F} (hd : Geometry d)
    (h : ContinuousOn f d.closed) : MemLp f 2 (volume.restrict d.Ω) := by
  have hm : IntegrableOn (fun x => ‖f x‖ ^ 2) d.closed volume :=
    (h.norm.pow 2).integrableOn_compact hd.compact
  have hi : MemLp f 2 (volume.restrict d.closed) :=
    (memLp_two_iff_integrable_sq_norm
      (h.aestronglyMeasurable hd.compact.measurableSet)).mpr hm
  exact hi.mono_measure (Measure.restrict_mono subset_closure le_rfl)

lemma classical (hd : Geometry d) {f : Field N}
    (hf : ∀ x ∈ d.closed, ContDiffAt ℝ 1 f x) :
    ∃ u : Space hd, Represents u (fieldJet f) := by
  have hu := mem_of_continuous hd (f := f) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  have hg : ContinuousOn (gradient f) d.closed :=
    (InnerProductSpace.toDual ℝ (E N)).symm.continuous.comp_continuousOn
      (fun x hx => ((hf x hx).continuousAt_fderiv (by decide)).continuousWithinAt)
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn (Omega := hd.openSet)
    (fun x hx => (hf x (subset_closure hx)).contDiffWithinAt) hu (mem_of_continuous hd hg)

end Corner.Physical
