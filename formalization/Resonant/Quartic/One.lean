module
public import Resonant.Quartic.Isolate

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
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}


def realWave (ξ : Wave) (s : ℂ) : Wave :=
  fun z x => s*ξ z x + star (s*ξ z x)

def forcing (M : Cylinder) (h : ℝ) (ξ : Wave) (s : ℂ) :=
  sourceW M h (realWave ξ s)

lemma force_rapid (hd : Strip.Valid M h) (hf : rapidWave ξ) (s : ℂ) :
    rapidWave (forcing M h ξ s) :=
  (sources hd (add_rapid (smul_rapid hf s) (star_rapid (smul_rapid hf s)))).2

lemma one_iff :
    OneQuartic v M h ξ s a ↔
      ∃ u, Restricted v M h 0 ξ (forcing M h ξ s) u ∧
        bracket (forcing M h ξ s) u = -(a:ℂ) :=
  ⟨fun ⟨u,hu,he,hh⟩ => ⟨u,⟨hu,he⟩,hh⟩,fun ⟨u,hu,hh⟩ => ⟨u,hu.1,hu.2,hh⟩⟩

lemma Isolated.one (I : Isolated v M L h c n 0 ξ) (s : ℂ) :
    ∃! a, OneQuartic v M h ξ s a := by
  let f := forcing M h ξ s
  have hf := force_rapid I.valid I.frame.1 s
  obtain ⟨u,hu,he⟩ := I.restricted hf
  have hv := I.value hf hu
  refine ⟨-(bracket f u).re,one_iff.mpr ⟨u,hu,by rw [Complex.ofReal_neg,neg_neg]; exact hv⟩,?_⟩
  intro a ha
  obtain ⟨w,hw,hg⟩ := one_iff.mp ha
  rw [he _ hw] at hg
  unfold f
  rw [hg,Complex.neg_re,Complex.ofReal_re,neg_neg]

theorem existence (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ) :
    ∃ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, 0 < n → (∀ σ, |L h n 0 σ| ≤ δ*h) →
      ∀ s : ℂ, ∃! Q, OneQuartic v M h (ψ h n 0) s Q :=
  ⟨margin v M,margin_pos hv.a_pos hm,(isolate hv hm hw).mono fun _ hh _ hn he =>
    (hh _ hn he).one⟩

lemma Isolated.compare (I : Isolated v M L h c n 0 ξ)
    (ha : OneQuartic v M h ξ s a) (hg : rapidWave g)
    (hw : Restricted v M h 0 ξ g w) :
    c * ‖(a:ℂ) + bracket (forcing M h ξ s) w‖ ≤
      waveNorm (forcing M h ξ s) * waveNorm (forcing M h ξ s - g) := by
  have hf := force_rapid I.valid I.frame.1 s
  obtain ⟨u,hu,hz⟩ := one_iff.mp ha
  have hd := I.difference hf hg hu hw
  have ht := norm_bound hf (sub_rapid hu.1.1 hw.1.1)
  rw [bracket_sub hf hu.1.1 hw.1.1,hz,← neg_add',norm_neg] at ht
  refine (mul_le_mul_of_nonneg_left ht I.pos.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hd (wave_nonneg _)


end Corner.Quartic
