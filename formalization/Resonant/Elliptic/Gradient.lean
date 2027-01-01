module
public import Resonant.Elliptic.Equation
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
public import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative

/-! Local C^{1,1/2} regularity of the precise representative. We first
bound both signs using De Giorgi, then apply the divergence-form estimate
with q = ∞. -/
@[expose] public noncomputable section
namespace Corner.Elliptic
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
variable {N n : ℕ}
open TauCeti.MeasureTheory

def half : ℝ≥0 := 1/2
lemma half_pos' : 0 < half := by norm_num [half]
lemma half_lt_one : half < 1 := by norm_num [half]

def LocHalf {F : Type*} [PseudoMetricSpace F] (O : Opens (E N)) (f : E N → F) :=
  ∀ x ∈ O, ∃ T ∈ 𝓝 x, ∃ K, HolderOnWith K half f T

abbrev precise {O : Opens (E N)} (u : W O) : Field N :=
  preciseRepresentative volume (W1p.value u)
abbrev preciseGrad {O : Opens (E N)} (u : W O) : E N → E N :=
  preciseRepresentative volume (W1p.gradient u)

lemma ae_precise {O : Opens (E N)} (u : W O) :
    ⇑(W1p.value u) =ᵐ[volume.restrict (O : Set (E N))] precise u :=
  ae_eq_restrict_preciseRepresentative O.isOpen (W1p.hasWeakFDerivOn u).locallyIntegrableOn

lemma ae_grad {O : Opens (E N)} (u : W O) :
    ⇑(W1p.gradient u) =ᵐ[volume.restrict (O : Set (E N))] preciseGrad u :=
  ae_eq_restrict_preciseRepresentative O.isOpen (W1p.locallyIntegrableOn_gradient u)

lemma LocHalf.cont {O : Opens (E N)} {F : Type*} [PseudoMetricSpace F] {f : E N → F}
    (h : LocHalf O f) : ContinuousOn f (O : Set (E N)) := by
  intro x hx
  obtain ⟨T,hT,K,hK⟩ := h x hx
  exact (hK.continuousOn half_pos' |>.continuousAt hT).continuousWithinAt

lemma precise_smooth {O : Opens (E N)} {u : W O} (hg : LocHalf O (preciseGrad u)) :
    ContDiffOn ℝ 1 (precise u) (O : Set (E N)) ∧ EqOn (gradient (precise u)) (preciseGrad u) O := by
  have hw := (W1p.hasWeakFDerivOn u).congr_ae_deriv ((ae_grad u).fun_comp (innerSL ℝ))
  obtain ⟨g,hg',hag,hd⟩ := hw.exists_contDiffOn_one_ae_eq
    ((innerSL ℝ).continuous.comp_continuousOn hg.cont)
  have he : EqOn (precise u) g (O : Set (E N)) :=
    eqOn_preciseRepresentative_of_continuousOn O.isOpen
      (W1p.hasWeakFDerivOn u).locallyIntegrableOn hag hg'.continuousOn
  refine ⟨hg'.congr he,fun x hx => ?_⟩
  have hh : HasFDerivAt (precise u) (innerSL ℝ (preciseGrad u x)) x :=
    (hd x hx).congr_of_eventuallyEq (he.eventuallyEq_of_mem (O.isOpen.mem_nhds hx))
  apply (InnerProductSpace.toDual ℝ (E N)).injective
  ext z
  rw [InnerProductSpace.toDual_apply_apply,inner_gradient_left,hh.fderiv]
  rfl

variable {O : Opens (E (n+1))} {u : W O} {A : Coeff (n+1)} {V : Field (n+1)}
  {x : E (n+1)} {r : ℝ}

lemma source_test (h : Bounds O A V) (hu : Equation A V u) (φ : 𝓓(O,ℝ)) :
    energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ volume O 2 φ) =
      (∫ y in (O : Set (E (n+1))), ⟪(0 : E (n+1)),gradient (φ : Field (n+1)) y⟫) +
       ∫ y in (O : Set (E (n+1))), -(V y * W1p.value u y) * φ y := by
  let v : W₀ O := ⟨W1p.ofTestFunctionₗ volume O 2 φ,W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  simp only [inner_zero_left,integral_zero,zero_add]
  refine (source h hu v).trans (integral_congr_ae ?_)
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with y hy
  exact congrArg (_ * ·) hy

lemma holder_grad (h : Bounds O A V) (hu : Equation A V u) :
    LocHalf O (preciseGrad u) := by
  intro x hx
  obtain ⟨r,hp,hr⟩ := Metric.mem_nhds_iff.mp (O.isOpen.mem_nhds hx)
  obtain ⟨C,hC⟩ := local_bounded h hu hp hr
  let T := thickening (r/4) (ball x (r/4))
  have ht : T ⊆ ball x (r/2) :=
    (Metric.thickening_ball _ _ _).trans (ball_subset_ball (by linarith))
  have htO : T ⊆ (O : Set (E (n+1))) :=
    ht.trans ((ball_subset_ball (half_le_self hp.le)).trans hr)
  have hm := Measure.restrict_mono (μ := volume) htO le_rfl
  have hw : MemLp (W1p.value u : Field (n+1)) ⊤ (volume.restrict T) :=
    memLp_top_of_bound ((Lp.aestronglyMeasurable _).mono_measure hm) C
      (hC.filter_mono (ae_mono (Measure.restrict_mono ht le_rfl)))
  have hf : MemLp (fun y => -(V y * W1p.value u y)) ⊤ (volume.restrict T) :=
    (show MemLp (fun y => V y * W1p.value u y) ⊤ _ from (h.lp.mono_measure hm).mul hw).neg
  obtain ⟨l,L,hell⟩ := h.elliptic
  obtain ⟨K,hK⟩ := h.lip
  have ha := holderOnWith_one.mpr (hK.mono htO)
  have hg : HolderOnWith 0 1 (fun _ => (0 : E (n+1))) T :=
    holderOnWith_one.mpr (LipschitzWith.const _).lipschitzOnWith
  obtain ⟨D,_,hD⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp
      (n := n) half_pos' half_lt_one half_lt_one.le (q := ⊤) le_top (by simp [half_lt_one.le])
      (lam := l) (Lam := L) (M := (K:ℝ) * (r/4) ^ ((1:ℝ≥0):ℝ))
  have hh := hD (u := u) (S := ball x (r/4)) (R := r/4)
    (hell.mono_set ((ball_subset_ball (by linarith)).trans hr)) ha hg
    le_rfl hf (source_test h hu) (by linarith) htO
  exact ⟨ball x (r/4),ball_mem_nhds _ (by linarith),_,hh⟩

end Corner.Elliptic
