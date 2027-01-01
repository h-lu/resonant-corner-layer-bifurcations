module
public import Resonant.GraphBounds.Estimate
public import Resonant.Doublet.Band

@[expose] public noncomputable section
namespace Corner.GraphBounds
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


def discrepancy (v : Normal) (M : Cylinder) (h a : ℝ) : Words.Pairing :=
  fun g f => cylinderForm v M h 0 g f - (a:ℂ) * bracket g f

lemma band_energy (H : Doublet.BandAt v M S L c C h) (hf : rapidWave f) (a : ℝ) :
    (h*M.ρ)^2 * size S f^2 / 2 ≤
      period * ‖discrepancy v M h a f f‖ + (a+S.d)*(period * waveNorm f^2) := by
  let y := Meridian.lift S hf
  have hv := lifted S hf
  have he := (div_le_div_of_nonneg_right (Rungs.weight_controls M h y)
    (show (0:ℝ) ≤ 2 by norm_num)).trans (H.bound y)
  have hp : 0 < h*M.ρ := mul_pos H.valid.hp H.valid.rho
  rw [min_eq_right (pow_le_one₀ hp.le H.length)] at he
  change _ ≤ (⟪y,operator S M h 0 y⟫_ℂ).re + S.d * ‖Meridian.J S.A y‖^2 at he
  rw [← H.valid.form H.scale 0 hv hv,hv.val.norm_sq] at he
  have hw := Complex.re_le_norm (discrepancy v M h a f f)
  conv_lhs at hw =>
    rw [discrepancy,Complex.sub_re,Compass.diag hf,← Complex.ofReal_pow,← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [size_eq S hf]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,waveJet] at he
  change _ ≤ period * (cylinderForm v M h 0 f f).re + S.d * (period * waveNorm f ^ 2) at he
  linarith only [he,mul_le_mul_of_nonneg_left hw Meridian.positive.le]

lemma energy_scale (H : Doublet.BandAt v M S L c C h) (hf : rapidWave f) (ha : |a| ≤ b) :
    size S f ^ 2 ≤ (2*(1+b+|S.d|)/M.ρ^2)*h^(-2:ℝ) *
      (period * ‖discrepancy v M h a f f‖ + period * waveNorm f^2) := by
  have hp := H.valid.hp
  have hr := H.valid.rho
  have hb := (abs_nonneg _).trans ha
  have hu := Meridian.positive
  have he := band_energy H hf a
  rw [mul_pow] at he
  rw [Real.rpow_neg hp.le,Real.rpow_two]
  field_simp
  linarith only [he,
    mul_le_mul_of_nonneg_right (add_le_add (le_trans (le_abs_self a) ha) (le_abs_self S.d))
      (show 0 ≤ period * waveNorm f^2 by positivity),
    show 0 ≤ period * waveNorm f^2 by positivity,
    show 0 ≤ (b+|S.d|) * (period * ‖discrepancy v M h a f f‖) by positivity]

lemma bound (H : Doublet.BandAt v M S L c C h) (hn : NearEnergy v M L c h n 0) (σ : Bool) :
    |L h n 0 σ| ≤ 3*c := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (H.toFine.band hn),
    abs_le.mp (H.sharp n 0 (H.toFine.lift hn) σ),H.error,H.short,H.toFine.pos]

lemma estimate (hm : ModelSmooth M) (hb : 0 ≤ b)
    (hh : ∀ᶠ i in R.l, Doublet.BandAt v M S L c C (R.h i))
    (ha : ∀ᶠ i in R.l, |B i| ≤ b) :
    Estimate R S (fun i => discrepancy v M (R.h i) (B i)) := by
  have hr := hm.1
  refine ⟨_,Variation.Growth.power R.scale (a := 2*(1+b+|S.d|)/M.ρ^2) (by positivity)
    (-2),?_⟩
  filter_upwards [hh,ha] with i hi he f hf
  exact energy_scale hi hf he


end Corner.GraphBounds
