module
public import Resonant.SeedEstimate.Effect

@[expose] public noncomputable section
namespace Corner.SeedEstimate
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
   {F G T : Family N} {L : ℕ → Line} {W : Coeff N}
open Shell ShellInvariant
open SeedSeries Velocity
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

variable {C M μ δ : ℝ} {ψ : Field N} {d : Data N} {η : Line}
open ShellRadial RadialGround ShellLevels RadialApprox


def north (p : Field N) (r : ℝ) := p (r • pole N)
def shift (p : Field N) (u : Line) := dot N (north p * u) u

lemma north_cont (hN : 1 ≤ N) (hp : ContinuousOn p (shell N).closed) :
    ContinuousOn (north p) band :=
  hp.comp (continuous_id.smul continuous_const).continuousOn
    (fun _ hr => scale_closed (Harmonic.pole_mem hN) hr)

lemma shift_bound (hN : 1 ≤ N) (hh : 0 < h)
    (hf : Continuous f) (hp : ContinuousOn p (shell N).closed)
    (hu : ContinuousOn u band) (he : dot N u u = 1)
    (hb : ∀ x ∈ (shell N).closed, |p x| ≤ h^n * f (fast h x))
    (hm : dot N (ShellMoment.mult f h u) (ShellMoment.mult f h u) ≤ M) :
    |shift p u| ≤ Real.sqrt M * h^n := by
  have hc := (north_cont hN hp).mul hu
  have hd : ContinuousOn ((h^n) • (ShellMoment.mult f h u)) band :=
    continuousOn_const.mul (ShellMoment.mult_cont hf hu _)
  have ht : dot N (north p * u) (north p * u) ≤
      dot N ((h^n) • (ShellMoment.mult f h u)) ((h^n) • (ShellMoment.mult f h u)) := by
    refine rad_mono N (hc.mul hc) (hd.mul hd) (fun r hr => ?_)
    have hy := Harmonic.pole_mem hN
    have ha := hb _ (scale_closed hy (inner_band hr))
    rw [fast,rho,scale_norm hy (inner_band hr)] at ha
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,ShellMoment.mult,north,← sq]
    rw [← mul_assoc,mul_pow,mul_pow,← _root_.sq_abs (p _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha _) (sq_nonneg _)
  rw [dot_scale] at ht
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [_root_.sq_abs,mul_pow,Real.sq_sqrt ((dot_nonneg N _).trans hm),mul_comm M]
  have hs := square_cross N hc hu
  rw [he,mul_one] at hs
  exact hs.trans (ht.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _)))

lemma Rate.shift (hf : Rate (shell N).closed n F) (hN : 3 ≤ N)
    (hv : Calibrated v) (D : Built v (0 : Field N) R)
    (hc : ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousOn (F h) (shell N).closed) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ δ, ∀ S : System N h (R h) (ShellInvariant.potential R h) δ,
      ∀ l, S.val l ≤ 1 → |SeedEstimate.shift (F h) (S.state l)| ≤ C*h^n := by
  obtain ⟨P,hP,hb⟩ := hf
  obtain ⟨M,hM,he⟩ := ShellMoment.weighted hN hv D hP.cont hP.growth
  refine ⟨Real.sqrt M,by positivity,?_⟩
  filter_upwards [hc,hb,he,self_mem_nhdsWithin] with h hc hb he hh δ S l hl
  exact shift_bound (by omega) hh hP.cont hc (S.ground l).cont (S.ground l).unit hb (he δ S l hl)


end Corner.SeedEstimate
