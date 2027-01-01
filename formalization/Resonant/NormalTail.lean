module
public import Resonant.Decay

/-! The equations for `2 close the polynomial expressions below under
differentiation, without a constant term independent of the decaying factors. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter Topology MeasureTheory
open scoped ContDiff
set_option autoImplicit false

namespace Decay

inductive Generated (u v : Line) : Line → Prop
  | profile : Generated u v u
  | slope : Generated u v (deriv u)
  | mode : Generated u v v
  | velocity : Generated u v (deriv v)
  | add {f g} : Generated u v f → Generated u v g → Generated u v (f+g)
  | mul {f g} : Generated u v f → Generated u v g → Generated u v (f*g)
  | coeff {f} : Generated u v f → ∀ a : ℝ, Generated u v (fun x => a*f x)
  | coord {f} : Generated u v f → Generated u v (fun x => x*f x)

variable {u v f : Line}

lemma Generated.fast (h : Generated u v f) (hu : Fast u) (hdu : Fast (deriv u))
    (hv : Fast v) (hdv : Fast (deriv v)) : Fast f := by
  induction h with
  | profile => exact hu
  | slope => exact hdu
  | mode => exact hv
  | velocity => exact hdv
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | coeff _ a hf => exact hf.const_mul a
  | coord _ hf => exact hf.coord

structure Pair (u v : Line) : Prop where
  us : ContDiff ℝ 2 u
  vs : ContDiff ℝ 2 v
  du : Generated u v (deriv (deriv u))
  dv : Generated u v (deriv (deriv v))

lemma Generated.closed (h : Generated u v f) (hp : Pair u v) :
    Differentiable ℝ f ∧ Generated u v (deriv f) := by
  induction h with
  | profile => exact ⟨hp.us.differentiable (by decide), .slope⟩
  | mode => exact ⟨hp.vs.differentiable (by decide), .velocity⟩
  | slope =>
    exact ⟨(show ContDiff ℝ (1+1) u from hp.us).deriv'.differentiable (by decide),hp.du⟩
  | velocity =>
    exact ⟨(show ContDiff ℝ (1+1) v from hp.vs).deriv'.differentiable (by decide),hp.dv⟩
  | @add f g _ _ hf hg =>
    refine ⟨hf.1.add hg.1,?_⟩
    have he : deriv (f+g) = deriv f + deriv g :=
      funext fun t => ((hf.1 t).hasDerivAt.add (hg.1 t).hasDerivAt).deriv
    rw [he]
    exact hf.2.add hg.2
  | @mul f g a b hf hg =>
    refine ⟨hf.1.mul hg.1,?_⟩
    have he : deriv (f*g) = deriv f * g + f * deriv g :=
      funext fun t => ((hf.1 t).hasDerivAt.mul (hg.1 t).hasDerivAt).deriv
    rw [he]
    exact (hf.2.mul b).add (a.mul hg.2)
  | @coeff f _ a hf =>
    refine ⟨hf.1.const_mul a,?_⟩
    have he : deriv (fun t => a*f t) = fun t => a*deriv f t :=
      funext fun t => ((hf.1 t).hasDerivAt.const_mul a).deriv
    rw [he]
    exact hf.2.coeff a
  | @coord f h hf =>
    refine ⟨differentiable_id.mul hf.1,?_⟩
    have he : deriv (fun x => x*f x) = f + (fun x => x * deriv f x) := by
      funext x
      simpa only [one_mul, Pi.add_apply, Pi.mul_def] using
        ((hasDerivAt_id' x).mul (hf.1 x).hasDerivAt).deriv
    rw [he]
    exact h.add hf.2.coord

lemma Generated.iterate (h : Generated u v f) (hp : Pair u v) (n : ℕ) :
    Generated u v (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact (ih.closed hp).2

lemma Generated.smooth (h : Generated u v f) (hp : Pair u v) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr (h.closed hp).1.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨(h.closed hp).1,by simp,ih (h.closed hp).2⟩

def correction (V : Line) : Line := fun x => V x - x

variable {V g : Line} {a : ℝ}

lemma correction_eq (h : Tangential.MatchedLine V) :
    deriv (deriv (correction V)) = fun x => (V x + x) * correction V x := by
  have hd := h.1.differentiable (by decide)
  have hh : deriv (correction V) = fun x => deriv V x - 1 :=
    funext fun x => ((hd x).hasDerivAt.sub (hasDerivAt_id' x)).deriv
  rw [hh]
  funext x
  rw [deriv_sub_const]
  unfold correction
  nlinarith [h.2.1 x]

lemma fast_correction (h : Tangential.MatchedLine V) : Fast (correction V) := by
  obtain ⟨B,hB⟩ := h.2.2
  refine fast_of_ode (P := fun x => V x + x) (h.1.sub contDiff_id) ?_
    (fun x => congrFun (correction_eq h) x) ?_
  · refine ⟨|B|+1,by positivity,fun x hx => ?_⟩
    have ht := hB x
    rw [abs_of_nonneg hx] at ht
    exact ht.trans ((le_abs_self _).trans (by linarith))
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ((b+B)/2)] with t ht
    linarith [(abs_le.mp (hB t)).1,le_abs_self t]

lemma fast_second (h : Tangential.MatchedLine V) :
    Fast (deriv (deriv (correction V))) := by
  have hc := fast_correction h
  have he : deriv (deriv (correction V)) =
      correction V * correction V + (fun t => 2*(t*correction V t)) := by
    rw [correction_eq h]
    funext t
    simp only [Pi.add_apply,Pi.mul_apply,correction]
    ring
  rw [he]
  exact (hc.mul hc).add (hc.coord.const_mul 2)

lemma pair (h : Tangential.MatchedLine V) (hg : ContDiff ℝ 2 g)
    (he : ∀ t, deriv (deriv g) t = (2 * V t - a) * g t) : Pair (correction V) g := by
  have hu : Generated (correction V) g (correction V) := .profile
  have hv : Generated (correction V) g g := .mode
  refine ⟨h.1.sub contDiff_id,hg,?_,?_⟩
  · have hf : deriv (deriv (correction V)) =
        correction V * correction V + (fun t => 2*(t*correction V t)) := by
      rw [correction_eq h]
      funext t
      simp only [Pi.add_apply,Pi.mul_apply,correction]
      ring
    rw [hf]
    exact (hu.mul hu).add (hu.coord.coeff 2)
  · have hf : deriv (deriv g) = (fun t => 2 * ((correction V * g) t)) +
        (fun t => 2 * (t * g t)) + (fun t => (-a) * g t) := by
      funext t
      rw [he]
      simp only [Pi.add_apply,Pi.mul_apply,correction]
      ring
    rw [hf]
    exact (((hu.mul hv).coeff 2).add (hv.coord.coeff 2)).add (hv.coeff (-a))

lemma correction_fast_all (h : Tangential.MatchedLine V) (j : ℕ) :
    Fast (iteratedDeriv j (correction V)) := by
  have hp : Pair (correction V) 0 := pair (a := 0) h (by exact contDiff_const) (by simp)
  have hu := fast_correction h
  have H := (Generated.profile (u := correction V) (v := 0)).iterate hp j
  exact H.fast hu (hu.first (fast_second h) hp.us) Fast.zero (by simpa using Fast.zero)

lemma mode_bound (hg : Tangential.LineMode V a g) (hv : Tangential.Confines V) :
    ∃ B > 0, ∀ x, 0 ≤ x → |g x| ≤ B := by
  obtain ⟨R,hr⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (hg.limits hv).1 1 one_pos)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (abs_nonneg R)) hg.1.continuous.abs.continuousOn
  refine ⟨|g t|+1,by positivity,fun x hx => ?_⟩
  rcases le_total R x with hx'|hx'
  · have h := hr x hx'
    rw [Real.dist_eq,sub_zero] at h
    linarith [abs_nonneg (g t)]
  · have h : |g x| ≤ |g t| := hm ⟨hx,hx'.trans (le_abs_self R)⟩
    linarith

lemma mode_fast_all (hv : Tangential.Confines V) (h : Tangential.MatchedLine V)
    (hg : Tangential.LineMode V a g) (j : ℕ) : Fast (iteratedDeriv j g) := by
  have hp := pair (a := a) h hg.1 (fun t => (hg.dd t).deriv)
  have hu := fast_correction h
  have hv' : Fast g := by
    refine fast_of_ode (P := fun t => 2*V t-a) hg.1 (mode_bound hg hv)
      (fun t => (hg.dd t).deriv) ?_
    obtain ⟨d,hd⟩ := hv.lower
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+a+d)] with t ht
    linarith [le_abs_self t,hd t]
  have hdv : Fast (deriv (deriv g)) := by
    have he : deriv (deriv g) = (fun t => 2 * ((correction V * g) t)) +
        (fun t => 2 * (t * g t)) + (fun t => (-a) * g t) := by
      funext t
      rw [(hg.dd t).deriv]
      simp only [Pi.add_apply,Pi.mul_apply,correction]
      ring
    rw [he]
    exact (((hu.mul hv').const_mul 2).add (hv'.coord.const_mul 2)).add (hv'.const_mul (-a))
  have H := (Generated.mode (u := correction V) (v := g)).iterate hp j
  exact H.fast hu (hu.first (fast_second h) hp.us) hv' (hv'.first hdv hg.1)

lemma tail_of_sides (f : Line) (hp : ∀ j, Fast (iteratedDeriv j f))
    (hm : ∀ j, Fast (iteratedDeriv j (fun t => f (-t)))) : Tail f := by
  intro j b hb
  obtain ⟨C,hC,hcp⟩ := hp j b hb
  obtain ⟨D,hD,hdm⟩ := hm j b hb
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hcp.and hdm)
  refine ⟨max C D,hC.trans_le (le_max_left _ _),|R|+1,by positivity,fun s hs => ?_⟩
  have hr : R ≤ |s| := by linarith [le_abs_self R]
  rcases le_total 0 s with h|h
  · have hp' := (hR _ hr).1
    rw [abs_of_nonneg h] at hp' ⊢
    exact hp'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hm' := (hR _ hr).2
    rw [iteratedDeriv_comp_neg,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
      one_mul,abs_of_nonpos h,neg_neg] at hm'
    rw [abs_of_nonpos h]
    exact hm'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

lemma correction_tail (h : Tangential.MatchedLine V) (he : Function.Even V) :
    Tail (fun t => V t - |t|) := by
  have hf (j : ℕ) : Fast (iteratedDeriv j (fun t => V t - |t|)) := by
    intro b hb
    obtain ⟨C,hC,hc⟩ := correction_fast_all h j b hb
    refine ⟨C,hC,?_⟩
    filter_upwards [hc,eventually_gt_atTop (0 : ℝ)] with t ht ht'
    have he' : (fun s => V s - |s|) =ᶠ[𝓝 t] correction V := by
      filter_upwards [lt_mem_nhds ht'] with s hs
      exact congrArg (fun x => V s - x) (abs_of_pos hs)
    rwa [he'.iteratedDeriv_eq j]
  refine tail_of_sides _ hf ?_
  have he' : ∀ t, V (-t) = V t := he
  simpa only [he',abs_neg] using hf

lemma mode_tail (hv : Tangential.Confines V) (h : Tangential.MatchedLine V)
    (hg : Tangential.LineMode V a g) : Tail g :=
  tail_of_sides g (mode_fast_all hv h hg) (mode_fast_all hv h (hg.reflect hv))

end Decay
end Corner
