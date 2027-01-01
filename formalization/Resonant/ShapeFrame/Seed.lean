module
public import Resonant.ShapeFrame.Projection
public import Resonant.WaveBounds.Demodulate
public import Resonant.TransportFlow.Inputs

@[expose] public noncomputable section
namespace Corner.ShapeFrame
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Quartic Compass
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : Meridian.H}
open Passage (ix)
open ShapePair (Rim Marks)
variable {V : Revolution} {B : ShapeStrip.Block v V} {ρ δ A : ℝ}

def spin (n : ℕ) (f : Wave) : Wave := fun z x => phase (n*x) * f z x

lemma spin_rapid (n : ℕ) (hf : rapidWave f) : rapidWave (spin n f) := by
  have he : spin n f = f * angular (fun x => phase (n*x)) :=
    funext fun _ => funext fun _ => mul_comm _ _
  rw [he]
  exact Ripple.tint hf (Carrier.harmonic n).circ

lemma demod_spin (n : ℕ) (f : Wave) : demodulate n (spin n f) = f := by
  funext z x
  rw [demodulate,spin,← mul_assoc,← Orbit.phase_add,neg_add_cancel,Orbit.phase_zero,one_mul]

lemma spin_norm (n : ℕ) (f : Wave) : waveNorm (spin n f) = waveNorm f := by
  rw [← WaveBounds.same_norm n (spin n f),demod_spin]

def seed (v : Normal) (n : ℕ) : Wave := spin n (Ripple.ground v)

lemma seed_rapid (hv : Calibrated v) (n : ℕ) : rapidWave (seed v n) :=
  spin_rapid n (Ripple.ground_ok hv)

lemma seed_norm (hv : Calibrated v) (n : ℕ) : waveNorm (seed v n) = 1 := by
  rw [seed,spin_norm,waveNorm,TransportFlow.ground_norm hv,Complex.one_re,Real.sqrt_one]

def chosen (v : Normal) (M : Cylinder) (L : Levels) : Traveling :=
  fun h n m => if H : ∃ u, PairFrame v M L h n m u ∧ Oriented (seed v n) u
    then H.choose else 0

lemma chosen_rapid (v : Normal) (M : Cylinder) (L : Levels) (h : ℝ) (n m : ℕ) :
    rapidWave (chosen v M L h n m) := by
  unfold chosen
  split
  · rename_i H
    exact H.choose_spec.1.1
  · exact zero_rapid

lemma choice (hv : Calibrated v) (H : Rim L h n m a r) (hn : n ≠ 0)
    (hs : S.L.potential = v.lower) (hd : Strip.Valid M h)
    (ho : ∀ k s, COrdered v M h m (modeIndex k s) (L h k m s)) :
    PairFrame v M L h n m (chosen v M L h n m) ∧
      Oriented (seed v n) (chosen v M L h n m) := by
  have he := frame H hn hs hd ho (seed_rapid hv n)
  rw [chosen,dite_eq_left he]
  exact he.choose_spec

def waves (B : ShapeStrip.Block v V) (ρ : ℝ) : Traveling := chosen v (B.Y ρ) (B.levels ρ)

end Corner.ShapeFrame
