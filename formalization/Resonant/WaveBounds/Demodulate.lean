module
public import Resonant.WaveBounds.Frame

@[expose] public noncomputable section
namespace Corner.WaveBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away GraphBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {σ : Bool} {α β : ℂ}
  {f g u w e d : Wave} {s r : List Letter} {D : Letter}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave} {X : ι → ℂ} {N : ι → ℕ}
variable {q : Point v M S L ψ c C}


lemma demod_rapid (hf : rapidWave f) (n : ℕ) : rapidWave (demodulate n f) := by
  have hs : Carrier.Circular (fun x => phase (-(n*x))) := by
    refine ⟨Orbit.phase_smooth.comp (contDiff_const.mul contDiff_id).neg,fun x => ?_⟩
    have he := (Carrier.harmonic n).circ.per x
    simp only [phase,Complex.ofReal_neg,mul_neg,Complex.exp_neg]
    exact congrArg Inv.inv he
  have he : demodulate n f = f * angular (fun x => phase (-(n*x))) :=
    funext fun _ => funext fun _ => mul_comm _ _
  rw [he]
  exact Ripple.tint hf hs

lemma same_norm (n : ℕ) (f : Wave) : waveNorm (demodulate n f) = waveNorm f := by
  have he : bracket (demodulate n f) (demodulate n f) = bracket f f := by
    unfold bracket
    congr 1
    funext z x
    simp only [demodulate,star_mul]
    rw [mul_comm (star (f z x)),mul_mul_mul_comm,Orbit.phase_cancel,one_mul]
  rw [waveNorm,waveNorm,he]

lemma demod_z (hf : rapidWave f) (n : ℕ) :
    dz (demodulate n f) = demodulate n (dz f) :=
  funext fun z => funext fun x => ((has_dz hf z x).const_mul (phase (-(n*x)))).deriv

lemma demod_x (hf : rapidWave f) (n : ℕ) :
    dx (demodulate n f) = demodulate n (dx f + (-Complex.I * n) • f) := by
  funext z x
  have h : HasDerivAt (fun t => phase (-(n*t)))
      (-(Complex.I*(n:ℂ))*phase (-(n*x))) x := by
    simpa only [neg_mul,Complex.ofReal_neg,Complex.ofReal_natCast,mul_neg] using
      Orbit.phase_deriv (-(n:ℝ)) x
  refine (h.mul (has_dx hf z x)).deriv.trans ?_
  simp only [demodulate,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma demod_phase (n : ℕ) (f : Wave) :
    gen .phase (demodulate n f) = demodulate n (gen .phase f) := by
  funext z x
  simp only [gen,demodulate,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

lemma lift_gen (hf : Tame R F) (hn : Cost R false (fun i => (N i : ℂ))) (D : Letter) :
    ∃ G, Tame R G ∧ ∀ i, gen D (demodulate (N i) (F i)) = demodulate (N i) (G i) := by
  cases D with
  | vertical => exact ⟨_,hf.step .vertical,fun i => demod_z (hf.rapid i) _⟩
  | angle =>
    exact ⟨_,(hf.step .angle).add (hf.mul (hn.mul_left (Cost.const R (-Complex.I)))),
      fun i => demod_x (hf.rapid i) _⟩
  | phase => exact ⟨_,hf.step .phase,fun i => demod_phase ..⟩

lemma lift_run (hf : Tame R F) (hn : Cost R false (fun i => (N i : ℂ))) (s : List Letter) :
    ∃ G, Tame R G ∧ ∀ i, run s (demodulate (N i) (F i)) = demodulate (N i) (G i) := by
  induction s with
  | nil => exact ⟨F,hf,fun _ => rfl⟩
  | cons d s ih =>
    obtain ⟨G,hg,he⟩ := ih
    obtain ⟨Y,hy,hh⟩ := lift_gen hg hn d
    exact ⟨Y,hy,fun i => by rw [run,he,hh]⟩

lemma Tame.demod (hf : Tame R F) (hn : Cost R false (fun i => (N i : ℂ))) :
    Tame R (fun i => demodulate (N i) (F i)) := by
  refine ⟨fun i => demod_rapid (hf.rapid i) _,fun s => ?_⟩
  obtain ⟨G,hg,he⟩ := lift_run hf hn s
  simp only [he,same_norm]
  exact hg.base


end Corner.WaveBounds
