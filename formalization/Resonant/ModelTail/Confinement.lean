module
public import Resonant.ModelTail.Testing

@[expose] public noncomputable section
namespace Corner.ModelTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {δ : ℝ}
open GraphBounds


lemma sq_power (n : ℕ) (f : Wave) (p : Plane) :
    sqFn (up n f) p = (|p.1|^n)^2 * sqFn f p := by
  simp only [sqFn,up,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow]

lemma exterior (S : Scale) (hc : 0 ≤ C) (hf : rapidWave f) (n : ℕ) :
    C * waveNorm (up n f)^2 ≤ waveNorm (times S.A (up n f))^2 +
      C * (C^n * waveNorm f)^2 := by
  have hu := up_rapid n hf
  have ht : WaveL2 (times S.A (up n f)) := (lifted S hu).weight.mem
  have ha := sq_int (Meridian.mem hf)
  have hb := sq_int (Meridian.mem hu)
  have hd := sq_int ht
  have he : C * Meridian.mass (up n f) ≤ Meridian.mass (times S.A (up n f)) +
      (C * (C^n)^2) * Meridian.mass f := by
    rw [Meridian.mass,Meridian.mass,Meridian.mass,← integral_const_mul,← integral_const_mul,
      ← integral_add hd (ha.const_mul _)]
    refine integral_mono (hb.const_mul _) (hd.add (ha.const_mul _)) fun p => ?_
    rcases le_total C |p.1| with hp|hp
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (sq_nonnegative ..))
      rw [sq_weight]
      exact mul_le_mul_of_nonneg_right (hp.trans (S.shift.lower _)) (sq_nonnegative ..)
    · refine le_add_of_nonneg_of_le (sq_nonnegative ..) ?_
      rw [sq_power,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hp n) _) hc)
        (sq_nonnegative ..)
  rw [Meridian.mass_eq ht,Meridian.mass_eq (Meridian.mem hu),Meridian.mass_eq (Meridian.mem hf)] at he
  apply le_of_mul_le_mul_left _ Meridian.positive
  linarith only [he]

lemma coercive (H : Rungs.Arc S M h δ) (hs : S.L.potential = v.lower)
    (hf : rapidWave f) (a : ℝ) :
    waveNorm (times S.A f)^2 / 2 ≤ (discrepancy v M h a f f).re +
      (a+S.d) * waveNorm f^2 := by
  let y := Meridian.lift S hf
  have ht := lifted S hf
  have he := H.controls (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp) y 0
  rw [Rungs.endpoint,Rungs.weight_eq] at he
  have hu : ‖Meridian.B S.A y‖^2 / 2 ≤
      (⟪y,operator S M h 0 y⟫_ℂ).re + S.d * ‖Meridian.J S.A y‖^2 :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by norm_num)).trans he
  rw [← H.valid.form hs 0 ht ht,ht.weight.norm_sq,ht.val.norm_sq,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hu
  change _ ≤ period * (cylinderForm v M h 0 f f).re + _ at hu
  rw [discrepancy,Complex.sub_re,Compass.diag hf,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  apply le_of_mul_le_mul_left _ Meridian.positive
  simp only [waveJet] at hu
  linarith only [hu]

def radius (S : Scale) (b : ℝ) := 2 * (b + |S.d|) + 5

lemma radius_ge (S : Scale) (hb : 0 ≤ b) : 2 ≤ radius S b := by
  unfold radius
  linarith [abs_nonneg S.d]

lemma iterate (hv : Calibrated v) (H : Rungs.Arc S M h δ)
    (hs : S.L.potential = v.lower) (hc : FlatForm.Control S M h c) (hc' : c ≤ 1)
    (hb : 0 ≤ b) (ha : a ≤ b) (hf : Solves v M h a f u) (n : ℕ) :
    4 * waveNorm (up (n+1) f)^2 ≤ waveNorm (up (n+1) u)^2 +
      4 * ((n:ℝ)+1)^2 * waveNorm (up n f)^2 +
      radius S b * ((radius S b)^(n+1) * waveNorm f)^2 := by
  have hr := (show (0:ℝ) ≤ 2 by norm_num).trans (radius_ge S hb)
  have he := exterior S hr hf.1 (n+1)
  have hh := coercive H hs (up_rapid (n+1) hf.1) a
  have ht := tested hv H.valid hs hc hc' hf n
  have hi := mul_le_mul_of_nonneg_right (add_le_add ha (le_abs_self S.d))
    (sq_nonneg (waveNorm (up (n+1) f)))
  unfold radius at *
  linarith only [he,hh,ht,hi,sq_nonneg (waveNorm (up (n+1) f) - waveNorm (up (n+1) u))]

end Corner.ModelTail
