module
public import Resonant.SlowSpan.Image

@[expose] public noncomputable section
namespace Corner.SlowSpan
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}

lemma off (D : Realization v M h m) (he : CMode v M h m a e)
    (ha : r < |a-c|) (hu : u ∈ band v M h m c r) : bracket e u = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨b,hb,hg⟩ := hu
    have hn : (a:ℂ) ≠ (b:ℂ) := Complex.ofReal_injective.ne
      (show a ≠ b from fun h => (not_le.mpr ha) (h.symm ▸ hb))
    have ht := (eigen_left D he hg.1).symm.trans (hg.2.2 e he.1)
    exact (mul_eq_zero.mp (show ((a:ℂ)-b)*bracket e u = 0 by
      rw [sub_mul,ht,sub_self])).resolve_left (sub_ne_zero.mpr hn)
  | zero => exact bracket_zero he.1
  | add f g hf hg ih₁ ih₂ => rw [bracket_add he.1 (rapid hf) (rapid hg),ih₁,ih₂,add_zero]
  | smul α f hf ih => rw [bracket_mul he.1 (rapid hf),ih,mul_zero]

theorem small (D : Realization v M h m) (hd : Meridian.Regular D.prob) (hr : 0 ≤ r)
    (hu : u ∈ band v M h m c r) (hf : rapidWave f) (hi : Image v M h m c u f) :
    waveNorm f ≤ r * waveNorm u := by
  have ht : waveNorm ((r:ℂ) • u) = r * waveNorm u := by
    have hh := read (Meridian.mem (rapid hu))
    rw [(hh.smul (r:ℂ)).normalized,hh.normalized,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg hr,mul_div_assoc]
  rw [← ht,← one_mul (waveNorm f)]
  apply mode_estimate D hd (smul_rapid (rapid hu) _) hf
  intro a e he
  have hh := hi e he.1
  rw [eigen_left D he (rapid hu),← sub_mul,← Complex.ofReal_sub] at hh
  rw [← hh,bracket_mul he.1 (rapid hu),norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_of_nonneg hr,one_mul]
  rcases le_or_gt |a-c| r with ha|ha
  · exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  rw [off D he ha hu,_root_.norm_zero,mul_zero,mul_zero]

end Corner.SlowSpan
