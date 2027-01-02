module
public import Resonant.Inverse.Basic

/-! A barrier for the inhomogeneous equation, used on both ends. -/
public noncomputable section
namespace Corner
open MeasureTheory Filter Topology Set
open scoped ContDiff
set_option autoImplicit false
variable {V u f P : Line} {b : ℝ}

namespace Decay

open Tangential in
lemma half_max {R C c : ℝ} (hs : ContDiff ℝ 2 u) (hc : 0 < c) (hz : u R ≤ 0)
    (hb : ∀ t, R ≤ t → u t ≤ C)
    (he : ∀ t, R ≤ t → 0 < u t → c*u t ≤ deriv (deriv u) t) :
    ∀ t, R ≤ t → u t ≤ 0 := by
  let S : Set Pt := {x | R ≤ x.1}
  have hu := contDiff_line hs
  intro t ht
  refine compare_nonpos (S := S) (f := liftLine u) (isClosed_le continuous_const continuous_fst)
    hu.continuous.continuousOn (fun _ _ => hu.contDiffAt)
    ⟨C,fun x hx => hb x.1 hx⟩ ?_ ?_ (t,0) ht
  · intro x hx hxi
    have hR : x.1 = R := le_antisymm (le_of_not_gt fun ht' =>
      hxi (mem_interior_iff_mem_nhds.mpr (show S ∈ 𝓝 x from
        (continuous_fst.continuousAt.eventually (lt_mem_nhds ht')).mono fun _ h => h.le))) hx
    simpa [liftLine,hR] using hz
  · intro a ha
    refine ⟨c*a,mul_pos hc ha,fun x hx hax => ?_⟩
    rw [lap_line]
    exact (mul_le_mul_of_nonneg_left hax hc.le).trans
      (he x.1 (interior_subset hx) (ha.trans_le hax))

open Tangential in
lemma forced_bound {C R : ℝ} (hs : ContDiff ℝ 2 u) (hC : 0 < C)
    (hb : 0 < b) (hr : 0 ≤ R) (hu : ∀ t, u t ≤ C)
    (he : ∀ t, deriv (deriv u) t = P t * u t - f t)
    (hP : ∀ t, R ≤ t → b^2+1 ≤ P t)
    (hf : ∀ t, R ≤ t → f t ≤ C * Real.exp (-b*t)) :
    ∀ t, R ≤ t → u t ≤ (C * Real.exp (b*R)) * Real.exp (-b*t) := by
  let g := expLine C (b*R) (-b)
  have hg : ContDiff ℝ 2 g := by unfold g expLine; fun_prop
  have pos (t) : 0 < g t := mul_pos hC (Real.exp_pos _)
  have hgg (t) : deriv (deriv g) t = b^2 * g t := by
    have h := expLine_lap C (b*R) (-b) (t,0)
    rw [lap_line,neg_sq] at h
    exact h
  have hz : (u-g) R ≤ 0 := by
    rw [Pi.sub_apply,sub_nonpos,show g R = C by simp [g,expLine]]
    exact hu R
  have hbound (t : ℝ) (_ : R ≤ t) : (u-g) t ≤ C :=
    (sub_le_self _ (pos t).le).trans (hu _)
  have he' (t) (ht : R ≤ t) (hp : 0 < (u-g) t) :
      b^2 * (u-g) t ≤ deriv (deriv (u-g)) t := by
    have hh : f t ≤ g t :=
      (hf t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (le_add_of_nonneg_left (mul_nonneg hb.le hr))) hC.le)
    rw [Pi.sub_apply] at hp ⊢
    have hh' : deriv (deriv (u-g)) t = deriv (deriv u) t - deriv (deriv g) t := by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
        (iteratedDeriv_sub (x := t) (n := 2) hs.contDiffAt hg.contDiffAt)
    rw [hh',he,hgg]
    nlinarith [mul_le_mul_of_nonneg_right (hP t ht) (by linarith [pos t] : 0 ≤ u t)]
  intro t ht
  rw [mul_assoc,← Real.exp_add]
  exact sub_nonpos.mp (half_max (hs.sub hg) (sq_pos_of_pos hb) hz hbound he' t ht)

lemma fast_forced (hs : ContDiff ℝ 2 u) (hu : ∃ C > 0, ∀ t, |u t| ≤ C)
    (he : ∀ t, deriv (deriv u) t = P t * u t - f t)
    (hp : Tendsto P atTop atTop) (hf : Fast f) : Fast u := by
  intro b hb
  obtain ⟨C,hC,hc⟩ := hu
  obtain ⟨D,hD,hd⟩ := hf b hb
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((hp.eventually (eventually_ge_atTop (b^2+1))).and hd))
  have hr := (hR R le_rfl).1
  have h₁ (t : ℝ) (ht : R ≤ t) := (hR t ht).2.1
  have h₂ (t : ℝ) (ht : R ≤ t) : |f t| ≤ (C+D) * Real.exp (-b*t) :=
    (hR t ht).2.2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hc' (t) : |u t| ≤ C+D := (hc t).trans (by linarith)
  have hh : 0 < C+D := by positivity
  have hneg : ∀ t, deriv (deriv (-u)) t = P t * (-u) t - (-f) t := by
    intro t
    simp [he]
    ring
  refine ⟨(C+D)*Real.exp (b*R),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R] with t ht
  exact abs_le'.mpr
    ⟨forced_bound hs hh hb hr (fun x => (le_abs_self _).trans (hc' x)) he h₁
      (fun x hx => (le_abs_self _).trans (h₂ x hx)) t ht,
    forced_bound hs.neg hh hb hr (fun x => (neg_le_abs _).trans (hc' x)) hneg h₁
      (fun x hx => (neg_le_abs _).trans (h₂ x hx)) t ht⟩

lemma Exponential.first (h : Exponential u) (hd : Exponential (deriv (deriv u)))
    (hs : ContDiff ℝ 2 u) : Exponential (deriv u) := by
  refine ⟨h.1.first hd.1 hs,?_⟩
  let v : Line := fun t => u (-t)
  have hv : ContDiff ℝ 2 v := hs.comp contDiff_id.neg
  have h₂ : deriv (deriv v) = fun t => deriv (deriv u) (-t) := by
    funext t
    simpa [iteratedDeriv_succ,iteratedDeriv_zero,v] using iteratedDeriv_comp_neg 2 u t
  have h' : Fast (deriv v) := h.2.first (by rw [h₂]; exact hd.2) hv
  refine (h'.const_mul (-1)).congr (Eventually.of_forall fun t => ?_)
  simp [v,deriv_comp_neg]

end Decay

lemma Matched.tendsto (h : Matched V) : Tendsto V atTop atTop := by
  obtain ⟨C,_,hc⟩ := h.2.2
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (a+C)] with t ht
  linarith [(abs_le.mp (hc t)).1,le_abs_self t]

lemma ShiftedSolve.decay_right (h : ShiftedSolve V f u b) (hv : Matched V)
    (hu : ∃ C > 0, ∀ t, |u t| ≤ C) (hf : Decay.Fast f) : Decay.Fast u := by
  have hp := tendsto_atTop_add_const_right atTop b
    (hv.tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  exact Decay.fast_forced h.1 hu (P := fun t => 2 * V t + b)
    (fun t => congrFun h.second t) hp hf

lemma ShiftedSolve.decay (h : ShiftedSolve V f u b) (hv : Matched V)
    (hu : ∃ C > 0, ∀ t, |u t| ≤ C) (hf : Decay.Exponential f) :
    Decay.Exponential u ∧ Decay.Exponential (deriv u) := by
  have h₀ : Decay.Exponential u := by
    refine ⟨h.decay_right hv hu hf.1,(h.reflect hv.even).decay_right hv ?_ hf.2⟩
    obtain ⟨C,hC,hc⟩ := hu
    exact ⟨C,hC,fun t => hc (-t)⟩
  refine ⟨h₀,h₀.first ?_ h.1⟩
  rw [h.second]
  have hP : PolynomialGrowth (fun t => 2 * V t + b) :=
    ((PolynomialGrowth.const 2).mul hv.growth).add (PolynomialGrowth.const b)
  exact (h₀.swap hP).sub hf

lemma solve_fast (hv : Matched V) (hn : ¬ ∃ z, LineMode V (-b) z)
    (hf : ContDiff ℝ ∞ f) (hi : Decay.Exponential f) :
    ∃ u, ShiftedSolve V f u b ∧ ContDiff ℝ ∞ u ∧
      Decay.Exponential u ∧ Decay.Exponential (deriv u) := by
  obtain ⟨W,d,hs⟩ := Energy.shift hv
  obtain ⟨y,_,hy,_⟩ := Energy.solve hs hn hf.continuous (hi.mem hf.continuous)
  exact ⟨_,hy,hy.smooth hv.smooth hf,hy.decay hv (Energy.rep_bounded y) hi⟩

end Corner
