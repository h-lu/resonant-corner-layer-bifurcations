module
public import Resonant.Quartic.Limit

@[expose] public noncomputable section
namespace Corner.Quartic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}


lemma wave_nonneg (u : Wave) : 0 ≤ waveNorm u := Real.sqrt_nonneg _

lemma norm_bound (hf : rapidWave f) (hg : rapidWave g) :
    ‖bracket f g‖ ≤ waveNorm f * waveNorm g := by
  have hu := read (Meridian.mem hf)
  have hv := read (Meridian.mem hg)
  rw [hu.bracket_eq hv,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Meridian.positive,
    hu.normalized,hv.normalized,div_mul_div_comm,Real.mul_self_sqrt Meridian.positive.le]
  exact div_le_div_of_nonneg_right (norm_inner_le_norm _ _) Meridian.positive.le

lemma norm_zero (hf : rapidWave f) (hh : waveNorm f = 0) : f = 0 := by
  have hp := read (Meridian.mem hf)
  rw [hp.normalized] at hh
  have h : rep f = 0 := norm_eq_zero.mp
    ((div_eq_zero_iff.mp hh).resolve_right (Real.sqrt_pos.2 Meridian.positive).ne')
  rw [h] at hp
  exact rapid_ext hf zero_rapid (hp.unique Rep.zero)

lemma basis_estimate (b : HilbertBasis ℕ ℂ H) (u f : H)
    (he : ∀ i, c * ‖⟪b i,u⟫_ℂ‖ ≤ ‖⟪b i,f⟫_ℂ‖) : c * ‖u‖ ≤ ‖f‖ := by
  by_cases hc : c ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _)).trans (norm_nonneg _)
  have hp := le_of_not_ge hc
  have hs := (sq_sum b u).mul_left (c^2)
  have hu : c^2*‖u‖^2 ≤ ‖f‖^2 := hasSum_le (fun i => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (he i) 2) hs (sq_sum b f)
  rw [← mul_pow] at hu
  nlinarith [norm_nonneg f]

lemma mode_estimate (D : Realization v M h m) (hr : Meridian.Regular D.prob) (hf : rapidWave f)
    (hu : rapidWave u)
    (he : ∀ a e, CMode v M h m a e → c * ‖bracket e u‖ ≤ ‖bracket e f‖) :
    c * waveNorm u ≤ waveNorm f := by
  obtain ⟨R⟩ := resolve D.prob
  have hg := read (Meridian.mem hf)
  have hw := read (Meridian.mem hu)
  rw [hw.normalized,hg.normalized,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (basis_estimate R.basis _ _ fun i => ?_) (Real.sqrt_nonneg _)
  obtain ⟨e,hm,hi⟩ := D.entry R hr i
  have ht := he _ _ hm
  rw [hi.bracket_eq hw,hi.bracket_eq hg,inner_smul_left,inner_smul_left,norm_div,norm_div,
    norm_mul,norm_mul,← mul_div_assoc,mul_left_comm] at ht
  exact le_of_mul_le_mul_left ((div_le_div_iff_of_pos_right (norm_pos_iff.mpr period_ne)).mp ht)
    (norm_pos_iff.mpr (by simpa using unit_ne))


end Corner.Quartic
