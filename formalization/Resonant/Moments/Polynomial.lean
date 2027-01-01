module
public import Resonant.Inverse.ForcedDecay

/-! Polynomial forcing in the progression 3n+1. In this progression descent
by three ends at the constant particular solution for the linear potential.
A smooth even extension leaves an exponentially decaying error. -/
public noncomputable section
namespace Corner
open MeasureTheory Filter Set Topology
open scoped ContDiff
set_option autoImplicit false
variable {u w V : Line}

lemma PolynomialGrowth.reflect (hu : PolynomialGrowth u) :
    PolynomialGrowth (fun t => u (-t)) := by
  obtain ⟨C,hC,n,hn⟩ := hu
  exact ⟨C,hC,n,fun t => by simpa using hn (-t)⟩

lemma PolynomialGrowth.constant_mul (hu : PolynomialGrowth u) (c : ℝ) :
    PolynomialGrowth (fun t => c * u t) := (PolynomialGrowth.const c).mul hu

lemma PolynomialGrowth.slope_mul (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hu₀ : PolynomialGrowth u) (hu₁ : PolynomialGrowth (deriv u))
    (hw₀ : PolynomialGrowth w) (hw₁ : PolynomialGrowth (deriv w)) :
    PolynomialGrowth (deriv (u*w)) := by
  rw [show deriv (u*w) = deriv u * w + u * deriv w from
    funext fun t => deriv_mul (hu.differentiable (by simp) t) (hw.differentiable (by simp) t)]
  exact (hu₁.mul hw₀).add (hu₀.mul hw₁)

lemma smooth_A (hV : ContDiff ℝ ∞ V) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (A V u) := by
  have h₁ := (contDiff_infty_iff_deriv.mp hu).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  change ContDiff ℝ ∞ (fun t => -iteratedDeriv 2 u t + 2 * V t * u t)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  exact h₂.neg.add ((contDiff_const.mul hV).mul hu)

namespace Moments

lemma power_second (k : ℕ) (s : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => x^(k+2)) s =
      ((k:ℝ)+2)*((k:ℝ)+1)*s^k := by
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [show deriv (fun x : ℝ => x^(k+2)) =
    fun x => ((k+2 : ℕ) : ℝ)*x^(k+1) by funext x; rw [deriv_pow_field]; rfl]
  rw [deriv_const_mul_field,deriv_pow_field]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

lemma model (n : ℕ) : ∃ P : Line, ContDiff ℝ ∞ P ∧ PolynomialGrowth P ∧
    PolynomialGrowth (deriv P) ∧ ∀ t, A id P t = t^(3*n+1) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1/2,contDiff_const,PolynomialGrowth.const _,?_,fun t => ?_⟩
    · simpa only [deriv_const'] using PolynomialGrowth.const 0
    · simp [A,iteratedDeriv_succ]; ring
  | succ n ih =>
    obtain ⟨P,hP,hg,hd,he⟩ := ih
    let m := 3*n+1
    let c : ℝ := ((m:ℝ)+2)*((m:ℝ)+1)/2
    let w : Line := fun t => t^(m+2)
    let q : Line := fun t => (1/2:ℝ) * w t
    let v : Line := fun t => c * P t
    have hw : ContDiff ℝ ∞ w := contDiff_id.pow _
    have hq : ContDiff ℝ ∞ q := contDiff_const.mul hw
    have hv : ContDiff ℝ ∞ v := contDiff_const.mul hP
    refine ⟨q+v,hq.add hv,((PolynomialGrowth.coord_pow _).constant_mul (1/2)).add
      (hg.constant_mul c),?_,fun t => ?_⟩
    · have h₁ : deriv q = fun t => (1/2:ℝ) * (((m+2 : ℕ) : ℝ) * t^((m+2)-1)) := by
        funext t
        unfold q w
        rw [deriv_const_mul_field,deriv_pow_field]
      have h₂ : deriv v = fun t => c * deriv P t := funext fun _ => deriv_const_mul_field _
      rw [show deriv (q+v) = deriv q + deriv v from funext fun t =>
        deriv_add (hq.differentiable (by simp) t) (hv.differentiable (by simp) t),h₁,h₂]
      exact (((PolynomialGrowth.coord_pow _).constant_mul _).constant_mul _).add
        (hd.constant_mul _)
    · rw [A_add id (hq.of_le (by simp)) (hv.of_le (by simp))]
      unfold q v
      rw [A_coeff,A_coeff,he,show 3*(n+1)+1 = (m+2)+1 by unfold m; omega,pow_succ]
      change 1/2 * (-iteratedDeriv 2 (fun t : ℝ => t^(m+2)) t + 2*t*t^(m+2)) +
        c * t^m = _
      rw [power_second]
      unfold c
      ring

lemma cutoff_derivative : PolynomialGrowth (deriv Real.smoothTransition) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc := hs.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 1))
  apply PolynomialGrowth.bounded (show 0 < |C|+1 by positivity)
  intro x
  by_cases h : x ∈ Icc (0:ℝ) 1
  · exact (hC x h).trans ((le_abs_self C).trans (by linarith))
  have hz : deriv Real.smoothTransition x = 0 := by
    simp only [mem_Icc,not_and] at h
    rcases lt_or_ge x 0 with hx|hx
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [gt_mem_nhds hx] with t ht
        exact Real.smoothTransition.zero_of_nonpos ht.le
      rw [he.deriv_eq,deriv_const]
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 1) := by
        filter_upwards [lt_mem_nhds (lt_of_not_ge (h hx))] with t ht
        exact Real.smoothTransition.one_of_one_le ht.le
      rw [he.deriv_eq,deriv_const]
  rw [hz,abs_zero]
  positivity

lemma even_extension (hu : ContDiff ℝ ∞ u) (hg : PolynomialGrowth u)
    (hd : PolynomialGrowth (deriv u)) :
    ∃ w : Line, ContDiff ℝ ∞ w ∧ PolynomialGrowth w ∧ PolynomialGrowth (deriv w) ∧
      Function.Even w ∧ ∀ x : ℝ, 1 < x → w =ᶠ[𝓝 x] u := by
  let g := Real.smoothTransition * u
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hχg : PolynomialGrowth Real.smoothTransition := PolynomialGrowth.bounded one_pos
    (fun t => by rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
                 exact Real.smoothTransition.le_one _)
  have hs : ContDiff ℝ ∞ g := hχ.mul hu
  have hsg : PolynomialGrowth g := hχg.mul hg
  have hsd : PolynomialGrowth (deriv g) :=
    PolynomialGrowth.slope_mul hχ hu hχg cutoff_derivative hg hd
  have hs' : ContDiff ℝ ∞ (fun t => g (-t)) := hs.comp contDiff_id.neg
  refine ⟨g + (fun t => g (-t)),hs.add hs',hsg.add hsg.reflect,?_,?_,fun x hx => ?_⟩
  · rw [show deriv (g + (fun t => g (-t))) = deriv g + deriv (fun t => g (-t)) from
      funext fun t => deriv_add (hs.differentiable (by simp) t) (hs'.differentiable (by simp) t)]
    refine hsd.add ?_
    have hh : deriv (fun t => g (-t)) = fun t => (-1) * deriv g (-t) := by
      funext t
      rw [deriv_comp_neg,neg_one_mul]
    rw [hh]
    exact hsd.reflect.constant_mul _
  · intro t
    simp [add_comm]
  · filter_upwards [lt_mem_nhds hx] with t ht
    simp [g,Real.smoothTransition.one_of_one_le ht.le,
      Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)]

lemma solve_power (hV : Matched V) (hn : ¬ ∃ w, LineMode V (-0) w)
    (n : ℕ) (he : Even (3*n+1)) :
    ∃ Y : Line, ContDiff ℝ ∞ Y ∧ PolynomialGrowth Y ∧ PolynomialGrowth (deriv Y) ∧
      ∀ t, A V Y t = t^(3*n+1) := by
  obtain ⟨P,hP,hg,hd,hA⟩ := model n
  obtain ⟨w,hw,hgw,hdw,hew,hwp⟩ := even_extension hP hg hd
  let f : Line := fun t => t^(3*n+1) - A V w t
  have hs : ContDiff ℝ ∞ f := (contDiff_id.pow _).sub (smooth_A hV.smooth hw)
  have hf : Function.Even f := by
    intro t
    change (-t)^(3*n+1) - A V w (-t) = _
    rw [he.neg_pow,← A_reflect hV.even,show (fun x => w (-x)) = w from funext hew]
  have hv : Tail (fun t => V t - |t|) := Decay.correction_tail hV.transfer hV.even
  have hr : Decay.Fast f := by
    refine ((hv.value.grow hg).coeff (-2)).1.congr ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hh := hwp t ht
    unfold f A
    rw [hh.iteratedDeriv_eq 2,hh.eq_of_nhds,abs_of_pos (by linarith : 0 < t)]
    have h := hA t
    simp only [A,id] at h
    linarith
  have hd' : Decay.Exponential f := ⟨hr,by rw [show (fun t => f (-t)) = f from funext hf]; exact hr⟩
  obtain ⟨u,hu,hcu,hdu,hdu'⟩ := solve_fast hV hn hs hd'
  obtain ⟨B,hB,hb⟩ := hdu.bounded hcu.continuous
  obtain ⟨C,hC,hc⟩ := hdu'.bounded (hcu.continuous_deriv (by simp))
  refine ⟨w+u,hw.add hcu,hgw.add (PolynomialGrowth.bounded hB hb),?_,fun t => ?_⟩
  · rw [show deriv (w+u) = deriv w + deriv u from funext fun t =>
      deriv_add (hw.differentiable (by simp) t) (hcu.differentiable (by simp) t)]
    exact hdw.add (PolynomialGrowth.bounded hC hc)
  · rw [A_add V (hw.of_le (by simp)) (hcu.of_le (by simp))]
    have hh := hu.2.2 t
    unfold f at hh
    linarith

end Moments
end Corner
