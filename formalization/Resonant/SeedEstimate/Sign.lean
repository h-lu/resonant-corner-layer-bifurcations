module
public import Resonant.SeedEstimate.North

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


lemma leading_cont (hf : Continuous f) (k : ℕ) (h : ℝ) :
    ContinuousOn (leading (N := N) k f h) (shell N).closed := by
  have hq : ContinuousOn quadrupole (shell N).closed :=
    fun _ hx => (quad_smooth (closed_ne hx)).continuousAt.continuousWithinAt
  have ha : Continuous (fast (N := N) h) := by unfold fast rho; fun_prop
  exact (continuousOn_const.mul hq).mul (hf.comp ha).continuousOn

lemma shift_front (hN : 3 ≤ N) (hp : ContinuousOn p (shell N).closed)
    (hf : Continuous f) (hu : ContinuousOn u band) (k : ℕ) (h : ℝ) :
    shift (p - leading k f h) u = shift p u - h^(k+1) * ShellMoment.average N f h u := by
  rw [shift,shift,ShellMoment.average,← dot_smul,← dot_sub (g := (h^(k+1)) • ShellMoment.mult f h u) N ((north_cont (by omega) hp).mul hu)
    (continuousOn_const.mul (ShellMoment.mult_cont hf hu h)) hu]
  refine rad_congr N fun r hr => ?_
  have hy := Harmonic.pole_mem (N := N) (by omega)
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,north,leading,fast,rho,
    ShellMoment.mult,quad_ray hy (band_pos (inner_band hr)),quad_pole hN,scale_norm hy (inner_band hr)]
  ring

theorem negative (hN : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R)
    (hc : Cut η (1/5)) (hC : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ δ, ∀ S : System N h (R h) (ShellInvariant.potential R h) δ,
      Accurate v η C S → ∀ l, S.val l ≤ 1 → h^2 * Harmonic.eigen N l ≤ v.a + δ/2 →
      shift (change U R (seed N k I χ) h) (S.state l) ∈
        Icc (-2*h^(k+1)) (-(h^(k+1))/4) := by
  obtain ⟨hi,f,hf,hg,he,_,hi'⟩ := hk.2.2.1
  have hn := ShellMoment.negative hN hv D hc hC hf.continuous hg hi hi'
  have ht := continuous_change (by omega) hv hk B D
  have hl : Continuous (ShellMoment.leading I f) := continuous_const.mul hf.continuous
  obtain ⟨M,hM,hm⟩ := (front hN hv hk B D hf hg he).shift hN hv D
    (ht.mono fun h ha => ha.sub (leading_cont hl _ _))
  filter_upwards [hn,ht,hm,NormalGap.tiny_mul (by norm_num : (0:ℝ)<1/4) M,self_mem_nhdsWithin]
    with h hn ht hm hh hp δ S ha l h₁ h₂
  change 0 < h at hp
  have hb := hm δ S l h₁
  rw [Pi.sub_apply,shift_front hN ht hl (S.ground l).cont,pow_succ h (k+1)] at hb
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  obtain ⟨hn₁,hn₂⟩ := hn δ S ha l h₁ h₂
  have h₀ := pow_nonneg hp.le (k+1)
  constructor <;> linarith only [hb₁,hb₂,mul_le_mul_of_nonneg_left hn₁ h₀,
    mul_le_mul_of_nonneg_left hn₂ h₀,mul_le_mul_of_nonneg_left hh h₀,h₀]


end Corner.SeedEstimate
