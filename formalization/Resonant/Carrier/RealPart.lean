module
public import Resonant.Carrier.Amplitudes

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


def twice (f : Wave) : Wave := f + star f

lemma twice_rapid (hf : rapidWave f) : rapidWave (twice f) :=
  add_rapid hf (star_rapid hf)

lemma norm_twice (hf : rapidWave f) : waveNorm (twice f) ≤ 2 * waveNorm f :=
  (wave_add hf (star_rapid hf)).trans_eq (by rw [Packets.waveNorm_star,two_mul])

lemma twice_point (f : Wave) (z x : ℝ) : ‖twice f z x‖ ≤ 2*‖f z x‖ :=
  (norm_add_le (f z x) (star (f z x))).trans_eq (by rw [norm_star,two_mul])

lemma twice_diff (f g : Wave) (z x : ℝ) :
    ‖twice f z x - twice g z x‖ ≤ 2*‖f z x - g z x‖ := by
  rw [twice,twice]
  simp only [Pi.add_apply,Pi.star_apply]
  rw [add_sub_add_comm,← star_sub]
  exact (norm_add_le ..).trans_eq (by rw [norm_star,two_mul])

def squareSource (M : Cylinder) (f : Wave) : Wave := fun z x => weight M x * (f z x)^2

lemma match_rhs (v : Normal) (M : Cylinder) (n : ℕ) (U : Line) (hs : ‖s‖ = 1) :
    rhs v (center M) (side M n U s) =
      squareSource M (twice (tensor v.φ (leading n U s))) := by
  funext z x
  have he : star (leading n U s x)*leading n U s x = 1 := by
    simpa only [sesq,leading_norm n U hs,one_pow,Complex.ofReal_one] using
      Strip.sesq_diag (leading n U s x)
  simp only [rhs,total,squareSource,center,side,weight,twice,tensor,forcingLine,axial,angular,
    Pi.add_apply,Pi.star_apply,Pi.mul_apply,star_mul,star_pow,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_pow]
  rw [Complex.star_def] at he
  linear_combination -2*(Nzero M x:ℂ)*(v.φ z:ℂ)^2 * he

lemma remodulate (he : WaveError (demodulate n ξ - LeadingWave v U) 0 0 c) (hs : ‖s‖ = 1)
    (z x : ℝ) :
    ‖(s • ξ) z x - tensor v.φ (leading n U s) z x‖ ≤ c := by
  have hr := he z x
  simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Function.uncurry_apply_pair,
    Pi.sub_apply,demodulate,LeadingWave] at hr
  have hm : phase (n*x) * phase (-(n*x)) = 1 := by
    rw [← Orbit.phase_add,add_neg_cancel,Orbit.phase_zero]
  have hh := factors hs.le (factors (Orbit.phase_norm (n*x)).le hr)
  rw [mul_sub,← mul_assoc,hm,one_mul,one_mul,one_mul] at hh
  rw [← show s*(ξ z x - phase (n*x)*(phase (U x)*(v.φ z:ℂ))) =
      (s • ξ) z x - tensor v.φ (leading n U s) z x by
    simp only [tensor,Pi.mul_apply,axial,angular,leading,Pi.smul_apply,smul_eq_mul]
    ring]
  exact hh


end Corner.Carrier
