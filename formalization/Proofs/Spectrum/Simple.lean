module
public import Proofs.Spectrum.Decay

/-! Orthogonality and simplicity for every classical L² mode. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped Topology

def wr (f g : Line) (t : ℝ) := deriv f t * g t - f t * deriv g t

lemma wr_deriv {f g : Line} {x a b : ℝ} (hu : DifferentiableAt ℝ f x)
    (hv : DifferentiableAt ℝ g x) (hu' : HasDerivAt (deriv f) a x)
    (hv' : HasDerivAt (deriv g) b x) :
    HasDerivAt (wr f g) (a*g x - f x*b) x := by
  convert (hu'.mul hv.hasDerivAt).sub (hu.hasDerivAt.mul hv') using 1
  · rfl
  · ring

lemma wr_lim {f g : Line} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 0) ∧ Tendsto (deriv f) l (𝓝 0))
    (hg : Tendsto g l (𝓝 0) ∧ Tendsto (deriv g) l (𝓝 0)) : Tendsto (wr f g) l (𝓝 0) := by
  unfold wr
  simpa using (hf.2.mul hg.1).sub (hf.1.mul hg.2)

namespace LineMode
variable {V f g : Line} {a b : ℝ} (hf : LineMode V a f) (hg : LineMode V b g)
include hf hg

lemma wr_d (t : ℝ) : HasDerivAt (wr f g) ((b-a)*(f t*g t)) t := by
  convert wr_deriv (hf.du t).differentiableAt (hg.du t).differentiableAt
    (hf.dd t) (hg.dd t) using 1
  ring

lemma orthogonal (hV : Confines V) (hne : a ≠ b) : (∫ t, f t * g t) = 0 := by
  have hi : Integrable (fun t => (b-a)*(f t*g t)) :=
    (hf.2.1.integrable_mul hg.2.1).const_mul _
  have he := integral_of_hasDerivAt_of_tendsto (hf.wr_d hg) hi
    (wr_lim (hf.limits_left hV) (hg.limits_left hV)) (wr_lim (hf.limits hV) (hg.limits hV))
  rw [integral_const_mul,sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne.symm)

omit hg in
lemma simple (hV : Confines V) (hg' : LineMode V a g) : ∃ c : ℝ, f = c • g := by
  have hd (t : ℝ) : HasDerivAt (wr f g) 0 t := by simpa using hf.wr_d hg' t
  obtain ⟨t,ht⟩ : ∃ t, g t ≠ 0 := by
    by_contra! hn
    exact hg'.ne (funext hn)
  have hc : Tendsto (wr f g) atTop (𝓝 (wr f g t)) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (is_const_of_deriv_eq_zero
      (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t)
  have he := tendsto_nhds_unique hc (wr_lim (hf.limits hV) (hg'.limits hV))
  unfold wr at he
  refine ⟨f t / g t, hf.match_Cauchy hV hg' (s := t) (div_mul_cancel₀ _ ht).symm ?_⟩
  field_simp
  linarith

omit hg in
lemma exists_nonzero : ∃ t, f t ≠ 0 := by
  by_contra! hn; exact hf.ne (funext hn)

omit hg in
lemma zero_symm (hV : Confines V) {t : ℝ} (ht : f t = 0) : f (-t) = 0 := by
  obtain ⟨c,hc⟩ := (hf.reflect hV).simple hV hf
  exact (congrFun hc t).trans (by simp [ht])

omit hg in
lemma last_zero (hV : Confines V) {x : ℝ} (hx : f x = 0) :
    ∃ t, 0 ≤ t ∧ f t = 0 ∧ ∀ s, t < s → f s ≠ 0 := by
  let S := {t | f t = 0}
  have hc : IsClosed S := isClosed_eq hf.1.continuous continuous_const
  obtain ⟨d,hd⟩ := hV.lower
  have hb : BddAbove S := by
    refine ⟨a+d,fun y hy => le_of_not_gt fun ht => ?_⟩
    exact hf.no_zero_tail hV (T := a+d) (fun s hs => by linarith [hd s,le_abs_self s]) ht.le hy
  have h1 : x ≤ sSup S := le_csSup hb hx
  have h2 : -x ≤ sSup S := le_csSup hb (hf.zero_symm hV hx)
  exact ⟨sSup S,by linarith,hc.csSup_mem ⟨x,hx⟩ hb,
    fun s hs he => hs.not_ge (le_csSup hb he)⟩

end LineMode
end Tangential

