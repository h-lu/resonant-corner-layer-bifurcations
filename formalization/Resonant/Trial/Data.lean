module
public import Resonant.Quartic.One

@[expose] public noncomputable section
namespace Corner.Trial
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


def size (h : ℝ) (u : Wave) := waveNorm u + waveNorm (dz u) + h * waveNorm (dx u)

lemma nonneg (hh : 0 ≤ h) (u : Wave) : 0 ≤ size h u :=
  add_nonneg (add_nonneg (wave_nonneg _) (wave_nonneg _)) (mul_nonneg hh (wave_nonneg _))

lemma le_size (hh : 0 ≤ h) (u : Wave) : waveNorm u ≤ size h u :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (wave_nonneg _)) (mul_nonneg hh (wave_nonneg _))

structure Stable (v : Normal) (M : Cylinder) (h R : ℝ) : Prop where
  positive : 0 < R
  bound : ∀ {f u}, rapidWave f → Quartic.Solves v M h 0 f u →
    size h u ≤ R * (waveNorm u + waveNorm f)

structure Residual (v : Normal) (M : Cylinder) (h η : ℝ) (f w : Wave) : Prop where
  rapid : rapidWave w
  pos : 0 ≤ η
  error : ∀ u, rapidWave u →
    ‖cylinderForm v M h 0 u w - bracket u f‖ ≤ η * size h u

lemma wave_add (hf : rapidWave f) (hg : rapidWave g) :
    waveNorm (f+g) ≤ waveNorm f + waveNorm g := by
  have ha := read (Meridian.mem hf)
  have hb := read (Meridian.mem hg)
  rw [(ha.add hb).normalized,ha.normalized,hb.normalized,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

lemma wave_smul (hf : rapidWave f) (s : ℂ) : waveNorm (s • f) = ‖s‖ * waveNorm f := by
  have ha := read (Meridian.mem hf)
  rw [(ha.smul s).normalized,ha.normalized,norm_smul,mul_div_assoc]

lemma normal (he : CMode v M h m a e) : waveNorm e = 1 := by
  rw [waveNorm,he.2.1,Complex.one_re,Real.sqrt_one]

lemma Stable.eigen (S : Stable v M h R) (he : CMode v M h 0 a e) (ha : |a| ≤ 1) :
    size h e ≤ R * 2 := by
  have ht : Quartic.Solves v M h 0 ((a:ℂ) • e) e :=
    ⟨he.1,fun w hw => by rw [he.2.2 w hw,bracket_mul hw he.1]⟩
  have hb := S.bound (smul_rapid he.1 _) ht
  rw [wave_smul he.1,normal he,Complex.norm_real,Real.norm_eq_abs,mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) S.positive.le)


end Corner.Trial
