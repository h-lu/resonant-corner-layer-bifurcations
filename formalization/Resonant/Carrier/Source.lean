module
public import Resonant.Carrier.Replacement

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


lemma leading_ok (hv : Calibrated v) (hl : Locked v M r U) (hs : ‖s‖ = 1) (n : ℕ) :
    Circular (leading n U s) := by
  obtain ⟨C,_,hc⟩ := phase_bound hv M
  exact (leading_tone n hs (hc _ _ hl)).circ

lemma replacement_uniform (hv : Calibrated v) (hm : ModelSmooth M) (hC : 0 < C) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (n : ℕ) (U : Line) (s : ℂ) (ξ : Wave),
      Locked v M (meridianK M h n) U → ‖s‖ = 1 → rapidWave ξ → waveNorm ξ = 1 →
      WaveError (demodulate n ξ - LeadingWave v U) 0 0 (C*h) →
      waveNorm (forcing M h ξ s - rhs v (center M) (side M n U s)) ≤ D * rate h := by
  obtain ⟨E,hE,he⟩ := Band.mult_uniform hm
  obtain ⟨A,hA,hb⟩ := (nzero hm).bound
  obtain ⟨B,hB,hφ⟩ := (fast (axial_rapid hv.smooth hv.tail)) 0
  let Y := waveNorm (axial v.φ)
  have hy : 0 ≤ Y := wave_nonneg _
  refine ⟨(E*(2*(C+B))+A*(2*C))*2 + A*(2*C)*(2*Y),by positivity,?_⟩
  filter_upwards [he,Strip.valid hm,Azimuth.small.eventually (ge_mem_nhds zero_lt_one)] with
    h hE' hd hh n U s ξ hl hs hf hn hi
  let f := s • ξ
  let g := tensor v.φ (leading n U s)
  have hc := leading_ok hv hl hs n
  have hg : Radial v.φ := ⟨hv.smooth,axial_rapid hv.smooth hv.tail⟩
  have hu : rapidWave f := smul_rapid hf s
  have hw : rapidWave g := tensor_ok hg hc
  have ht : waveNorm (twice f) ≤ 2 := by
    have hx := norm_twice hu
    rw [wave_smul hf,hs,hn,one_mul,mul_one] at hx
    exact hx
  have ht' : waveNorm (twice g) ≤ 2*Y := by
    have hx := tensor_bound hg hc fun x => (leading_norm n U hs x).le
    rw [one_mul] at hx
    exact (norm_twice hw).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hm' (z x : ℝ) : ‖twice f z x - twice g z x‖ ≤ 2*(C*h) :=
    (twice_diff f g z x).trans (mul_le_mul_of_nonneg_left (remodulate hi hs z x) (by norm_num))
  have hv' (z x : ℝ) : ‖twice f z x‖ ≤ 2*(C+B) := by
    have hm : ‖g z x‖ ≤ B := by
      have ht := hφ z x
      rw [pow_zero,one_mul] at ht
      exact (factors ht (leading_norm n U hs x).le).trans_eq (mul_one _)
    have hh' := norm_sub_le (g z x) (g z x - f z x)
    rw [sub_sub_cancel,norm_sub_rev (g z x)] at hh'
    refine (twice_point f z x).trans (mul_le_mul_of_nonneg_left (hh'.trans ?_) (by norm_num))
    linarith only [hm,show ‖f z x - g z x‖ ≤ C*h from remodulate hi hs z x,
      mul_le_of_le_one_right hC.le hh]
  rw [match_rhs v M n U hs]
  have hh' := hd.hp
  have hz := rate_pos hh'
  have eps := le_rate hh'.le
  refine (replacement hd (twice_rapid hu) (twice_rapid hw) hE' hb hv' hm').trans ?_
  calc
    _ ≤ (E*rate h*(2*(C+B))+A*(2*(C*rate h)))*2 + A*(2*(C*rate h))*(2*Y) := by
      have := wave_nonneg (twice f)
      have := wave_nonneg (twice g)
      gcongr
    _ = _ := by ring


end Corner.Carrier
