module
public import Resonant.CubicDecay.Actual

@[expose] public noncomputable section
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}


open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

def tone (n : ℕ) (f : Wave) : Wave := fun z x => phase (n*x) * f z x

lemma tone_rapid (hf : rapidWave f) (n : ℕ) : rapidWave (tone n f) := by
  have he : tone n f = f * angular (fun x => phase (n*x)) :=
    funext fun _ => funext fun _ => mul_comm _ _
  rw [he]
  exact Ripple.tint hf (Carrier.harmonic n).circ

lemma tone_norm (n : ℕ) (f : Wave) : waveNorm (tone n f) = waveNorm f := by
  suffices he : bracket (tone n f) (tone n f) = bracket f f by rw [waveNorm,he,waveNorm]
  unfold bracket
  congr 1
  funext z x
  simp only [tone,star_mul]
  rw [mul_assoc,← mul_assoc (star (phase _)),Orbit.phase_cancel,one_mul]

lemma tone_dx (hf : rapidWave f) (n : ℕ) :
    dx (tone n f) = (Complex.I * (n:ℂ)) • tone n f + tone n (dx f) := by
  funext z x
  refine ((Orbit.phase_deriv (n:ℝ) x).mul (has_dx hf z x)).deriv.trans ?_
  simp only [Complex.ofReal_natCast,tone,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma tone_cancel (n : ℕ) (f : Wave) : tone n (demodulate n f) = f := by
  funext z x
  rw [tone,demodulate,← mul_assoc,← Orbit.phase_add,add_neg_cancel,Orbit.phase_zero,one_mul]

def osc (n : ℕ) (f g : Wave) := bracket (star f) (tone n g)

lemma parts (hf : rapidWave f) (hg : rapidWave g) (n : ℕ) :
    (n:ℝ) * ‖osc n f g‖ ≤ ‖osc n (dx f) g‖ + ‖osc n f (dx g)‖ := by
  have ht := tone_rapid hg n
  have he := parts_x (star_rapid hf) ht
  rw [Flux.dx_star hf,tone_dx hg,Quartic.bracket_add (star_rapid hf)
    (smul_rapid ht _) (tone_rapid (dx_rapid hg) _),Quartic.bracket_mul (star_rapid hf) ht] at he
  have hh : (Complex.I * (n:ℂ)) * osc n f g = -(osc n (dx f) g + osc n f (dx g)) := by
    unfold osc
    linear_combination he
  have h := congrArg norm hh
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_natCast,norm_neg] at h
  exact h.trans_le (norm_add_le ..)

end Corner.CubicDecay
