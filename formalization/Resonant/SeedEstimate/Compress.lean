module
public import Resonant.SeedEstimate.Sign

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


def factor (p : Field N) (x : E N) := quadrupole x * north p ‖x‖

lemma factor_cont (hN : 1 ≤ N) (hp : ContinuousOn p (shell N).closed) :
    ContinuousOn (factor p) (shell N).closed :=
  continuous_share (F := fun _ => p) (h := 0) hN hp

lemma compression (hN : 2 ≤ N) (hz : ContinuousOn z (shell N).closed)
    (hf : ContinuousOn f band) (hp : ContinuousOn p (sphere N)) (hq : ContinuousOn q (sphere N)) :
    Pairing (shell N) (factor z * angularLift f p) (angularLift f q) =
      shift z f * Angular.quad p q := by
  have hc := ((factor_cont (by omega) hz).mul (lift_cont hf hp)).mul (lift_cont hf hq)
  apply ShellPolar.separate hN hc (north z * f * f) (quadrupole * p * q)
  intro y hy t ht
  have hr := inner_band (shifted ht)
  simp only [Pi.mul_apply,lift_scale hy hr,factor,scale_norm hy hr,quad_ray hy (band_pos hr)]
  ring

def Low (d : Data N) (h : ℝ) (u z : Field N) (ε : ℝ) :=
  ∀ a ψ, Mode d h u a ψ → a ≤ 1 → norm₂ d (z * ψ) ≤ ε

lemma Low.mono {u z : Field N} (he : Low d h u z a) (hab : a ≤ b) : Low d h u z b :=
  fun c ψ hm hc => (he c ψ hm hc).trans hab

structure Bounds (p : Field N) (k : ℕ) (U R : Family N) (C h : ℝ) : Prop where
  cont : ContinuousOn (change U R p h) (shell N).closed
  seed : Low ((shell N).mean p) h (U h) (change U R p h) (C*h^(k+1))
  base : Low (shell N) h (R h) (change U R p h) (C*h^(k+1))
  error : Low (shell N) h (R h) (change U R p h - factor (change U R p h)) (C*h^(2*k+2))

theorem bounds (hN : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Bounds (seed N k I χ) k U R C h := by
  have hd := seed_geometry (by omega) hk
  have ht := geometry (N := N) (by omega)
  have hf := continuous_change (by omega) hv hk B D
  have ho := order (by omega) hv hk B D
  have hr := D.reference hv ht
  obtain ⟨a,ha,ha'⟩ := ho.mode hd (B.reference hv hd) hf
  obtain ⟨b,hb,hb'⟩ := ho.mode ht hr hf
  obtain ⟨c,hc,hc'⟩ := (angle hN hv hk B D).mode ht hr
    (hf.mono fun h hh => hh.sub (continuous_share (by omega) hh))
  refine ⟨a+b+c,by positivity,?_⟩
  filter_upwards [ha',hb',hc',hf,self_mem_nhdsWithin] with h ha' hb' hc' hf hh
  change 0 < h at hh
  exact ⟨hf,Low.mono ha' (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    Low.mono hb' (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    Low.mono hc' (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩


end Corner.SeedEstimate
