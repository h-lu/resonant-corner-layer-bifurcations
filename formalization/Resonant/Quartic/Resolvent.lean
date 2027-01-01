module
public import Resonant.Quartic.Parseval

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


def Solves (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f u : Wave) :=
  rapidWave u ∧ ∀ w, rapidWave w → cylinderForm v M h m w u = bracket w f

lemma eigen_left (D : Realization v M h m) (hg : CMode v M h m a g) (hu : rapidWave u) :
    cylinderForm v M h m g u = (a:ℂ)*bracket g u := by
  rw [← form_conj D hu hg.1,hg.2.2 u hu,map_mul,Complex.conj_ofReal,bracket_conj hu hg.1]

lemma scalar (D : Realization v M h m) (hg : CMode v M h m a g) (hu : Solves v M h m f u) :
    (a:ℂ)*bracket g u = bracket g f :=
  (eigen_left D hg hu.1).symm.trans (hu.2 _ hg.1)

lemma norm_gap (D : Realization v M h m) (hr : Meridian.Regular D.prob) (hf : rapidWave f)
    (hu : Solves v M h m f u)
    (hz : ∀ a e, CMode v M h m a e → c ≤ |a| ∨ bracket e u = 0) :
    c * waveNorm u ≤ waveNorm f := by
  apply mode_estimate D hr hf hu.1
  intro a e he
  rw [← scalar D he hu,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rcases hz a e he with ha|h
  · exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  simp [h]

lemma Gap.bound (hv : Calibrated v) (hd : Strip.Valid M h) (hg : Gap v M h m)
    (hf : rapidWave f) (hu : Solves v M h m f u) :
    h^8 * waveNorm u ≤ waveNorm f := by
  obtain ⟨S,hs⟩ := scale hv.lower
  exact norm_gap ((hd.bound S).data hs m) (Orbit.regular _ m) hf hu
    (fun a e he => .inl (hg a e he).le)

lemma Gap.value (hv : Calibrated v) (hd : Strip.Valid M h) (hg : Gap v M h m)
    (hf : rapidWave f) (hu : CInverse v M h m f u) (hw : rapidWave w) :
    h^8 * ‖bracket w u‖ ≤ waveNorm w * waveNorm f := by
  refine (mul_le_mul_of_nonneg_left (norm_bound hw hu.1) (by positivity : 0 ≤ h^8)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hg.bound hv hd hf ⟨hu.1,hu.2.1⟩) (wave_nonneg _)


end Corner.Quartic
