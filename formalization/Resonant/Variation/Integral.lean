module
public import Resonant.Variation.Time

/-! Commutation with differentiation on the contour. For a data
variation only differentiability with a uniform bound is required. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
variable {I : Set ℝ} {m : Line}
variable {G : ℝ → ℝ → ℂ}

abbrev OnAngles (I : Set ℝ) (G : ℝ → ℝ → ℂ) :=
  Tower (patch I) (Regular I) Prod.fst (fun x => G x.2)

def integralJet (G : ℝ → ℝ → ℂ) (k : ℕ) (t : ℝ) :=
  ∫ θ in angles, iteratedDeriv k (G θ) t

lemma jet_cont (hz : OnAngles I G) (k : ℕ) (ht : t ∈ I) :
    ContinuousOn (fun θ => iteratedDeriv k (G θ) t) angles :=
  (hz.level k t ht).1

lemma jet_deriv (hi : IsOpen I) (hz : OnAngles I G) (k : ℕ) (ht : t ∈ I) :
    HasDerivAt (integralJet G k) (integralJet G (k+1) t) t := by
  obtain ⟨B,hb⟩ := (hz.level (k+1) t ht).2
  let s := I ∩ {u : ℝ | ∀ θ ∈ angles, ‖iteratedDeriv (k+1) (G θ) u‖ ≤ B}
  have hs : s ∈ 𝓝 t := inter_mem (hi.mem_nhds ht) hb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u θ => iteratedDeriv k (G θ) u) (F' := fun u θ => iteratedDeriv (k+1) (G θ) u)
    (μ := volume.restrict angles) (bound := fun _ => B) hs ?_
    ((jet_cont hz k ht).integrableOn_compact isCompact_Icc)
    ((jet_cont hz _ ht).aestronglyMeasurable measurableSet_Icc)
    ?_ (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_).2
  · filter_upwards [hi.mem_nhds ht] with u hu
    exact (jet_cont hz k hu).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ u hu
    exact hu.2 θ hθ
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ u hu
    have h := eventually_principal.mp hz.smooth (u,θ) ⟨hu.1,hθ⟩
    rw [iteratedDeriv_succ]
    exact ((smooth_iter h k).differentiableAt (by simp)).hasDerivAt

lemma integral_iter (hi : IsOpen I) (hz : OnAngles I G) (k : ℕ) :
    EqOn (iteratedDeriv k (integralJet G 0)) (integralJet G k) I := by
  induction k with
  | zero => simp [EqOn]
  | succ k ih =>
    intro u hu
    rw [iteratedDeriv_succ]
    exact ((jet_deriv hi hz k hu).congr_of_eventuallyEq
      (ih.eventuallyEq_of_mem (hi.mem_nhds hu))).deriv

lemma integral_smooth (hi : IsOpen I) (hz : OnAngles I G) (ht : t ∈ I) :
    ContDiffAt ℝ ∞ (integralJet G 0) t := by
  suffices h : ContDiffOn ℝ ∞ (integralJet G 0) I from h.contDiffAt (hi.mem_nhds ht)
  apply contDiffOn_of_differentiableOn_deriv
  intro k _ u hu
  refine (jet_deriv hi hz k hu).differentiableAt.differentiableWithinAt.congr ?_ ?_
  · exact (iteratedDerivWithin_of_isOpen hi).trans (integral_iter hi hz k)
  · exact (iteratedDerivWithin_of_isOpen hi).trans (integral_iter hi hz k) hu

def factor (F : ℝ → ℂ → ℂ) (m : Line) (t : ℝ) :=
  oddQ (F t) (-(m t : ℂ))

lemma factor_eq (hr : 0 < r) (hsr : r < R) (hd : DiskAt F m t R)
    (hm : |m t| < r^2/2) :
    factor F m t = integralJet (integrand F m r) 0 t := by
  have hx : ‖-(m t : ℂ)‖ < r^2 := by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact hm.trans (half_lt_self (by positivity))
  have ha : AnalyticOnNhd ℂ (F t) (closedBall 0 r) := by
    intro z hz
    exact (hd.2.2 z (by simpa using closedBall_subset_ball hsr hz)).1
  rw [factor,← contour_eq hr hx ha hd.2.1,contour,← integral_const_mul]
  simp only [kernel,sub_neg_eq_add,integralJet,iteratedDeriv_zero,integrand]

structure Window (F : ℝ → ℂ → ℂ) (m : Line) (I : Set ℝ) (r R : ℝ) : Prop where
  op : IsOpen I
  pos : 0 < r
  lt : r < R
  disk : ∀ t ∈ I, DiskAt F m t R
  bound : ∃ C : ℝ, ∀ t ∈ I, ∀ z : ℂ, ‖z‖ < R → ‖F t z‖ ≤ C
  small : ∀ t ∈ I, |m t| < r^2/2

namespace Window

variable (p : Window F m I r R)
include p

lemma reg : OnAngles I (integrand F m r) := by
  obtain ⟨_,h⟩ := p.bound
  exact regular_contour (strip_of_disk p.op p.disk h) p.pos p.lt
    (fun u hu => (p.disk u hu).1) p.small

lemma eq : EqOn (factor F m) (integralJet (integrand F m r) 0) I :=
  fun u hu => factor_eq p.pos p.lt (p.disk u hu) (p.small u hu)

lemma smooth (ht : t ∈ I) : ContDiffAt ℝ ∞ (factor F m) t :=
  (integral_smooth p.op p.reg ht).congr_of_eventuallyEq (p.eq.eventuallyEq_of_mem (p.op.mem_nhds ht))

lemma iter (k) (ht : t ∈ I) :
    iteratedDeriv k (factor F m) t = integralJet (integrand F m r) k t :=
  ((p.eq.eventuallyEq_of_mem (p.op.mem_nhds ht)).iteratedDeriv_eq k).trans
    (integral_iter p.op p.reg k ht)

end Window

lemma angle_estimate {b : ℝ} {g : ℝ → ℂ} (hg : ∀ θ ∈ angles, ‖g θ‖ ≤ b) :
    ‖∫ θ in angles, g θ‖ ≤ b * (2*π) := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) isCompact_Icc.measure_lt_top hg
  simpa [angles,Real.volume_real_Icc,max_eq_left (by positivity : (0:ℝ) ≤ 2*π)] using h

lemma var_integral (hi : IsOpen I) (ha : a ∈ I)
    (hc : ∀ u ∈ I, ContinuousOn (fun θ => G θ u) angles)
    (hb : ∀ u ∈ I, ∀ θ ∈ angles, VariationBound (G θ) u C) :
    VariationBound (fun u => ∫ θ in angles, G θ u) a (C*(2*π)) := by
  classical
  have hm : AEStronglyMeasurable (fun θ => deriv (G θ) a) (volume.restrict angles) := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] a)
      (f := fun u θ => if u ∈ I then slope (G θ) a u else 0) ?_ ?_
    · intro u
      by_cases hu : u ∈ I
      · simp only [ite_eq_left hu,slope_def_module]
        exact (continuousOn_const.smul ((hc _ hu).sub (hc _ ha))).aestronglyMeasurable
          measurableSet_Icc
      · simp only [ite_eq_right hu]; exact aestronglyMeasurable_const
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      refine (hasDerivAt_iff_tendsto_slope.mp (hb a ha θ hθ).1.hasDerivAt).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hi.mem_nhds ha)] with u hu
      simp only [ite_eq_left hu]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun u θ => G θ u)
    (F' := fun u θ => deriv (G θ) u) (bound := fun _ => C) (hi.mem_nhds ha)
    (by filter_upwards [hi.mem_nhds ha] with u hu
        exact (hc u hu).aestronglyMeasurable measurableSet_Icc)
    ((hc _ ha).integrableOn_compact isCompact_Icc) hm
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ u hu
        exact (hb u hu θ hθ).2.2)
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ u hu
        exact (hb u hu θ hθ).1.hasDerivAt)
  refine ⟨h.2.differentiableAt,angle_estimate fun θ hθ => (hb a ha θ hθ).2.1,?_⟩
  rw [h.2.deriv]
  exact angle_estimate fun θ hθ => (hb a ha θ hθ).2.2

end Corner.Variation
