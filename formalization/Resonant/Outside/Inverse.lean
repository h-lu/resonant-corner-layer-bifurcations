module
public import Resonant.Outside.Second

/-! Resolvent estimates, comparison and the fixed point in physical L². -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}

namespace Operator
variable (A : Operator hd) {f g : H d}

def inv : H d →L[ℝ] Space hd := A.coercive.formSolutionMap (J hd)

lemma solves (f : H d) (z : Space hd) : A.form (A.inv f) z = ⟪f,J hd z⟫ :=
  A.coercive.apply_formSolutionMap _ _ _

lemma estimate (f : H d) : A.δ*‖J hd (A.inv f)‖ ≤ ‖f‖ := by
  have h := A.value_lower (A.inv f)
  rw [A.solves,sq,← mul_assoc] at h
  rcases (norm_nonneg (J hd (A.inv f))).eq_or_lt with hz | hp
  · rw [← hz,mul_zero]; exact norm_nonneg _
  exact le_of_mul_le_mul_right (h.trans (real_inner_le_norm _ _)) hp

lemma fixed (T : H d → H d) (hk : 0 ≤ K) (hl : K < A.δ)
    (ht : ∀ f g, ‖T f - T g‖ ≤ K*‖f-g‖) :
    ∃ z : Space hd, A.inv (T (J hd z)) = z := by
  let P := fun f => J hd (A.inv (T f))
  let L : ℝ≥0 := ⟨K/A.δ, div_nonneg hk A.dp.le⟩
  have hc : ContractingWith L P := by
    refine ⟨show K/A.δ < (1:ℝ) from (div_lt_one A.dp).mpr hl,
      lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro f g
    unfold P
    rw [← map_sub,← map_sub]
    apply le_of_mul_le_mul_left _ A.dp
    exact ((A.estimate _).trans (ht f g)).trans_eq (by
      change _ = A.δ * (K / A.δ * _)
      rw [← mul_assoc,mul_div_cancel₀ _ A.dp.ne'])
  let f := hc.fixedPoint P
  have he : P f = f := hc.fixedPoint_isFixedPt
  exact ⟨A.inv (T f),congrArg (fun g => A.inv (T g)) he⟩

lemma compare (hf : ⇑f ≤ᵐ[volume.restrict d.Ω] ⇑g) :
    ⇑(J hd (A.inv f)) ≤ᵐ[volume.restrict d.Ω] ⇑(J hd (A.inv g)) := by
  have hc : ∀ᵐ x ∂volume.restrict d.Ω, J hd (A.inv f - A.inv g) x ≤ 0 := by
    apply A.nonpos
    intro z hz
    rw [map_sub,sub_apply,A.solves,A.solves,sub_nonpos,
      inner_ae (U := f) (W := J hd z) EventuallyEq.rfl EventuallyEq.rfl,
      inner_ae (U := g) (W := J hd z) EventuallyEq.rfl EventuallyEq.rfl]
    refine integral_mono_ae ((Lp.memLp f).integrable_mul (Lp.memLp _))
      ((Lp.memLp g).integrable_mul (Lp.memLp _)) ?_
    exact (hf.and hz).mono fun _ h => mul_le_mul_of_nonneg_right h.1 h.2
  rw [map_sub] at hc
  filter_upwards [hc,Lp.coeFn_sub (J hd (A.inv f)) (J hd (A.inv g))] with x hx hx'
  rw [hx',Pi.sub_apply,sub_nonpos] at hx
  exact hx

def source (v : Field N) (x : E N) := A.V x * v x - A.k * Lap v x

lemma source_cont (hv : ClassicalField d v) : ContinuousOn (A.source v) d.closed :=
  (A.cont.mul (classical_cont hv)).sub (continuousOn_const.mul (lap_cont hv.1))

def load (hv : ClassicalField d v) : H d :=
  (mem_of_continuous hd (A.source_cont hv)).toLp _

lemma load_eq (hv : ClassicalField d v) :
    ⇑(A.load hv) =ᵐ[volume.restrict d.Ω] A.source v :=
  (mem_of_continuous hd (A.source_cont hv)).coeFn_toLp

lemma realize (hv : ClassicalField d v) :
    ⇑(J hd (A.inv (A.load hv))) =ᵐ[volume.restrict d.Ω] v := by
  obtain ⟨z,hz⟩ := Physical.classical hd (f := v) (fun _ hx => (hv.1 _ hx).of_le (by decide))
  have he : z = A.inv (A.load hv) := by
    apply A.coercive.eq_formSolutionMap
    intro w
    have hw := (rep w).sobolev
    have hg := green hd hv hw
    erw [integral_add ((mem_of_continuous hd (lap_cont hv.1)).integrable_mul hw.1)
      (int_inner (d := d) hz.sobolev.2.1 hw.2.1)] at hg
    have hgrad : ⟪G hd z,G hd w⟫ = -(∫ x in d.Ω, Lap v x * J hd w x) := by
      rw [L2.inner_def,G_val (hd := hd) w,J_val]
      refine Eq.trans ?_ (eq_neg_of_add_eq_zero_right hg)
      apply integral_congr_ae
      filter_upwards [grad hz] with x hx
      rw [hx]
      rfl
    erw [A.eval,hgrad,inner_ae (A.load_eq hv) (W := J hd w) EventuallyEq.rfl,Pairing,
      mul_neg,neg_add_eq_sub,← integral_const_mul,← integral_sub (A.int z w)
      (((mem_of_continuous hd (lap_cont hv.1)).integrable_mul (Lp.memLp _)).const_mul _)]
    apply integral_congr_ae
    filter_upwards [val hz] with x hx
    rw [hx,source,Pi.mul_apply]
    ring
  rw [← he]
  exact val hz

end Operator
end Corner.Outside
