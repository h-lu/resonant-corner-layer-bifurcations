module
public import Corner.Normal
public import Proofs.Lines

/-! Two-sided exponential estimates for the one-dimensional profiles.
The normal form has an unbounded linear potential. We first use a barrier
on the positive half-line, then close the estimates under differentiation
by using the two differential equations. -/
@[expose] public noncomputable section
namespace Corner.Decay
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false

/-- Every fixed positive exponential rate, on the right. -/
def Fast (f : Line) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ C > 0, ∀ᶠ x in atTop, |f x| ≤ C * Real.exp (-b*x)

namespace Fast

variable {f g : Line}

lemma zero : Fast 0 := by
  intro b hb
  refine ⟨1,one_pos,Eventually.of_forall fun x => ?_⟩
  simp
  exact (Real.exp_pos _).le

lemma add (hf : Fast f) (hg : Fast g) : Fast (f + g) := by
  intro b hb
  obtain ⟨C,hC,hc⟩ := hf b hb
  obtain ⟨D,hD,hd⟩ := hg b hb
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hc,hd] with x hu hv
  rw [Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

lemma const_mul (hf : Fast f) (r : ℝ) : Fast (fun x => r * f x) := by
  intro b hb
  obtain ⟨C,hC,hc⟩ := hf b hb
  refine ⟨(|r|+1)*C,by positivity,?_⟩
  filter_upwards [hc] with x hu
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (by linarith) hu (abs_nonneg _) (by positivity)

lemma mul (hf : Fast f) (hg : Fast g) : Fast (f*g) := by
  intro b hb
  obtain ⟨C,hC,hc⟩ := hf (b/2) (by positivity)
  obtain ⟨D,hD,hd⟩ := hg (b/2) (by positivity)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hc,hd] with x hu hv
  rw [Pi.mul_apply,abs_mul]
  refine (mul_le_mul hu hv (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add]
  ring_nf

lemma coord (hf : Fast f) : Fast (fun x => x * f x) := by
  intro b hb
  obtain ⟨C,hC,hc⟩ := hf (b+1) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventually_ge_atTop (0 : ℝ)] with x hu hx
  rw [abs_mul,abs_of_nonneg hx]
  have ht : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  refine (mul_le_mul ht hu (abs_nonneg _) (Real.exp_pos x).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add]
  ring_nf

lemma first (hf : Fast f) (h₂ : Fast (deriv (deriv f))) (hs : ContDiff ℝ 2 f) :
    Fast (deriv f) := by
  intro b hb
  obtain ⟨C,hC,hc⟩ := hf b hb
  obtain ⟨D,hD,hd⟩ := h₂ b hb
  obtain ⟨R,hr⟩ := eventually_atTop.1 (hc.and hd)
  refine ⟨C+C+D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R] with x hx
  have hde := hs.differentiable (by decide)
  have hdf := (show ContDiff ℝ (1+1) f from hs).deriv'.differentiable (by decide)
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f (show x < x+1 by linarith)
    hs.continuous.continuousOn hde.differentiableOn
  rw [add_sub_cancel_left,div_one] at he
  obtain ⟨z,hz,he'⟩ := exists_deriv_eq_slope (deriv f) hy.1 hdf.continuous.continuousOn
    hdf.differentiableOn
  have he'' := (eq_div_iff (sub_ne_zero.mpr hy.1.ne')).mp he'
  have hmono (t : ℝ) (ht : x ≤ t) : Real.exp (-b*t) ≤ Real.exp (-b*x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hb.le))
  have hu : |deriv f y| ≤ (C+C) * Real.exp (-b*x) := by
    rw [he,add_mul]
    exact (abs_sub _ _).trans (add_le_add ((hr (x+1) (by linarith)).1.trans
      (mul_le_mul_of_nonneg_left (hmono _ (by linarith)) hC.le)) (hr x hx).1)
  have hv : |deriv f y - deriv f x| ≤ D * Real.exp (-b*x) := by
    rw [← he'',abs_mul,abs_of_pos (sub_pos.mpr hy.1)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hy.2])).trans ?_
    exact (hr z (hx.trans hz.1.le)).2.trans (mul_le_mul_of_nonneg_left (hmono _ hz.1.le) hD.le)
  rw [add_mul]
  exact (show |deriv f x| ≤ |deriv f y| + |deriv f y - deriv f x| by
    simpa only [sub_sub_cancel] using abs_sub (deriv f y) (deriv f y - deriv f x)).trans
    (add_le_add hu hv)

end Fast

open Tangential in
lemma barrier {f P : Line} (hs : ContDiff ℝ 2 f) {B T b : ℝ}
    (hB : 0 < B) (hb : 0 < b) (hbound : ∀ x, T ≤ x → f x ≤ B)
    (he : ∀ x, T ≤ x → deriv (deriv f) x = P x * f x)
    (hp : ∀ x, T ≤ x → b^2 ≤ P x) :
    ∀ x, T ≤ x → f x ≤ (B * Real.exp (b*T)) * Real.exp (-b*x) := by
  let S : Set Pt := {x | T ≤ x.1}
  let g := liftLine (expLine B (b*T) (-b))
  have hg : ContDiff ℝ 2 g := contDiff_line (by unfold expLine; fun_prop)
  have hn : ∀ x, 0 ≤ g x := fun x => mul_nonneg hB.le (Real.exp_pos _).le
  have hu := contDiff_line hs
  have hh := hu.sub hg
  intro t ht
  rw [mul_assoc,← Real.exp_add]
  change liftLine f (t,0) ≤ g (t,0)
  apply sub_nonpos.mp
  refine compare_nonpos (S := S) (f := liftLine f - g) (isClosed_le continuous_const continuous_fst)
    hh.continuous.continuousOn (fun _ _ => hh.contDiffAt)
    ⟨B,fun x hx => (sub_le_self _ (hn x)).trans (hbound x.1 hx)⟩ ?_ ?_ (t,0) ht
  · intro x hx hxi
    have hT : x.1 = T := le_antisymm (le_of_not_gt fun ht' =>
      hxi (mem_interior_iff_mem_nhds.mpr (show S ∈ 𝓝 x from
        (continuous_fst.continuousAt.eventually (lt_mem_nhds ht')).mono fun _ h => h.le))) hx
    rw [Pi.sub_apply,sub_nonpos]
    have hgt : g x = B := by simp [g,liftLine,expLine,hT]
    exact (hbound _ hx).trans_eq hgt.symm
  · intro a ha
    refine ⟨b^2*a,by positivity,fun x hx hax => ?_⟩
    have ht' : T ≤ x.1 := interior_subset hx
    rw [lap_sub hu.contDiffAt hg.contDiffAt, lap_line]
    have he' : lap g x = b^2*g x := by unfold g; rw [expLine_lap,neg_sq]; rfl
    rw [he']
    change a ≤ f x.1 - g x at hax
    change _ ≤ deriv (deriv f) x.1 - _
    rw [he _ ht']
    refine (mul_le_mul_of_nonneg_left hax (sq_nonneg b)).trans ?_
    rw [mul_sub]
    exact sub_le_sub (mul_le_mul_of_nonneg_right (hp _ ht') (by linarith [hn x])) le_rfl

lemma fast_of_ode {f P : Line} (hs : ContDiff ℝ 2 f)
    (hbound : ∃ B > 0, ∀ x, 0 ≤ x → |f x| ≤ B)
    (he : ∀ x, deriv (deriv f) x = P x * f x) (hp : Tendsto P atTop atTop) : Fast f := by
  intro b hb
  obtain ⟨B,hB,hf⟩ := hbound
  obtain ⟨T,ht⟩ := eventually_atTop.1
    ((eventually_ge_atTop (0 : ℝ)).and (hp.eventually (eventually_ge_atTop (b^2))))
  have hu := barrier (P := P) hs hB hb (T := T)
    (fun x hx => (le_abs_self _).trans (hf x (ht x hx).1)) (fun x _ => he x) (fun x hx => (ht x hx).2)
  have hv := barrier (P := P) hs.neg hB hb (T := T)
    (fun x hx => (neg_le_abs _).trans (hf x (ht x hx).1))
    (fun x _ => by simp [he]) (fun x hx => (ht x hx).2)
  refine ⟨B*Real.exp (b*T),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T] with x hx
  exact abs_le'.mpr ⟨hu _ hx,hv _ hx⟩

end Corner.Decay
