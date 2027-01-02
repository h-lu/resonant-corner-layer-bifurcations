module
public import Resonant.Compass.Laws

@[expose] public noncomputable section
namespace Corner.Orientation
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}
open Compass
variable {δ ρ : ℝ}


lemma wave_le (hf : rapidWave f) (hg : rapidWave g) :
    |waveNorm f - waveNorm g| ≤ waveNorm (f-g) := by
  have h₁ := Trial.wave_add (sub_rapid hf hg) hg
  have h₂ := Trial.wave_add (sub_rapid hg hf) hf
  rw [sub_add_cancel] at h₁ h₂
  have he : waveNorm (g-f) = waveNorm (f-g) := by
    simpa using Trial.wave_smul (sub_rapid hf hg) (-1)
  rw [he] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

lemma unit_norm (_hu : rapidWave u) (he : bracket u u = 1) : waveNorm u = 1 := by
  rw [waveNorm,he,Complex.one_re,Real.sqrt_one]

lemma distance (hu : rapidWave u) (hf : rapidWave f) (hg : rapidWave g) :
    |‖bracket u f‖ - ‖bracket g u‖| ≤ waveNorm u * waveNorm (f-g) := by
  have hb := Quartic.norm_bound hu (sub_rapid hf hg)
  rw [bracket_sub hu hf hg] at hb
  rw [← bracket_conj hu hg,RCLike.norm_conj]
  exact (abs_norm_sub_norm_le _ _).trans hb

lemma coarse (E : Quartic.Duo u (star u)) (hf : rapidWave f) (hξ : rapidWave ξ)
    (ho : Oriented ξ u) (hn : 7/8 ≤ waveNorm f)
    (hd : waveNorm (f - ξ) ≤ 1/8) (hp : waveNorm (Quartic.project u (star u) f) ≤ 1/8) :
    1/4 ≤ ‖bracket u f‖ ∧ 1/8 ≤ ‖bracket ξ u‖ := by
  have h₁ := (abs_le.mp (distance E.fst hf hξ)).1
  have h₂ := (abs_le.mp (distance E.snd hf hξ)).2
  have h₃ := (abs_le.mp (distance E.fst hf hξ)).2
  have h₄ := (abs_le.mp (wave_le hf
    (add_rapid (smul_rapid E.fst (bracket u f)) (smul_rapid E.snd (bracket (star u) f))))).2.trans hp
  have h₅ := Trial.wave_add (smul_rapid E.fst (bracket u f)) (smul_rapid E.snd (bracket (star u) f))
  rw [Trial.wave_smul E.fst,Trial.wave_smul E.snd] at h₅
  rw [unit_norm E.fst E.left_norm] at h₁ h₃ h₅
  rw [unit_norm E.snd E.right_norm] at h₂ h₅
  constructor <;> linarith [ho.2]


end Corner.Orientation
