module
public import Resonant.Moments.Sign

/-! Unbounded orders in `8, equation (8.1). -/
public noncomputable section
namespace Corner
open MeasureTheory Filter Set Topology
open scoped ContDiff
set_option autoImplicit false

lemma Moments.duality {V f u Y : Line} {k : ℕ}
    (hs : ShiftedSolve V f u 0) (hd : Decay.Exponential u) (hd' : Decay.Exponential (deriv u))
    (hy : ContDiff ℝ ∞ Y) (hg : PolynomialGrowth Y) (hg' : PolynomialGrowth (deriv Y))
    (he : ∀ t, A V Y t = t ^ k) (hi : Integrable (fun t => f t * Y t)) :
    (∫ t, t^k * u t) = ∫ t, f t * Y t := by
  have hw (t : ℝ) : HasDerivAt (Tangential.wr u Y) (t^k * u t - f t * Y t) t := by
    have h₂ := (show ContDiff ℝ (1+1) u from hs.1).deriv'.differentiable (by decide) t
    have h₃ := (contDiff_infty_iff_deriv.mp hy).2.differentiable (by simp) t
    convert Tangential.wr_deriv (hs.1.differentiable (by decide) t)
      (hy.differentiable (by simp) t) h₂.hasDerivAt h₃.hasDerivAt using 1
    have h := he t
    simp only [A,iteratedDeriv_succ,iteratedDeriv_zero] at h
    rw [hs.second,← h]
    ring
  have hj := (hd.swap (PolynomialGrowth.coord_pow k)).int
    ((continuous_id.pow _).mul hs.1.continuous)
  have hw' : Decay.Exponential (Tangential.wr u Y) := (hd'.grow hg).sub (hd.grow hg')
  have h := integral_of_hasDerivAt_of_tendsto hw (hj.sub hi) hw'.limits.1 hw'.limits.2
  rwa [integral_sub hj hi,sub_zero,sub_eq_zero] at h

theorem largeMoments (v : Normal) (hv : Calibrated v) (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ Even k ∧ ∃ I, Moment v k I := by
  let f : Line := fun t => v.φ t ^ 2
  have hs : ContDiff ℝ ∞ f := hv.smooth.pow _
  have hd : Decay.Exponential f := hv.tail.value.pow (by decide : 0 < 2)
  obtain ⟨u,hu,_,hdu,hdu'⟩ := solve_fast hv.lower hv.no_zero hs hd
  have he := hu.even hv.lower.even (fun t => congrArg (· ^ 2) (hv.even t)) hv.no_zero
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (Moments.sign hv.lower hu (fun t => pow_pos (hv.pos t) _) hdu he)
  let j := 2*(m+n)+1
  let k := 3*j+1
  have hev : Even k := ⟨3*(m+n)+2,by unfold k j; omega⟩
  obtain ⟨Y,hY,hg,hg',heq⟩ := Moments.solve_power hv.lower hv.no_zero j hev
  have hi : Integrable (fun t => f t * Y t) := (hd.grow hg).int
    (hs.continuous.mul hY.continuous)
  have hn' := hn k (by unfold k j; omega) hev
  rw [Moments.duality hu hdu hdu' hY hg hg' heq hi] at hn'
  exact ⟨k,by unfold k j; omega,hev,_,mul_ne_zero two_ne_zero hn',Y,hY,hg,heq,hi,rfl⟩

end Corner
