module
public import Resonant.Orientation.Phase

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


structure Test (ξ f : Wave) (ε : ℝ) : Prop where
  reference : rapidWave ξ
  normalized : waveNorm ξ = 1
  rapid : rapidWave f
  near : waveNorm (f-ξ) ≤ 1/8
  oriented : bracket ξ f = (‖bracket ξ f‖:ℂ)
  unit : |waveNorm f ^ 2 - 1| ≤ ε
  cross : ‖bracket (star f) f‖ ≤ ε

lemma Test.bound (H : Test ξ f ε) : |waveNorm f - 1| ≤ ε := by
  calc
    _ ≤ |waveNorm f - 1| * |waveNorm f + 1| :=
      le_mul_of_one_le_right (abs_nonneg _) (by
        exact le_trans (le_add_of_nonneg_left (wave_nonneg _)) (le_abs_self _))
    _ ≤ _ := by rw [← abs_mul,mul_comm,← sq_sub_sq,one_pow]; exact H.unit

theorem Test.stable (H : Test ξ f ε) (E : Quartic.Duo u (star u))
    (ho : Oriented ξ u) (he : ε ≤ 1/8)
    (hp : waveNorm (Quartic.project u (star u) f) ≤ ε) :
    waveNorm (f-u) ≤ 127*ε := by
  have hn := abs_le.mp H.bound
  obtain ⟨ha,hρ⟩ := coarse E H.rapid H.reference ho (by linarith) H.near (hp.trans he)
  have hm := minority E H.rapid ha (by linarith) H.cross hp
  have ht := phase_error E H.rapid H.reference H.normalized ho hρ H.oriented hm H.bound
  have h₁ := Trial.wave_add (sub_rapid H.rapid (smul_rapid E.fst (bracket u f)))
    (smul_rapid E.fst (bracket u f - 1))
  rw [Trial.wave_smul E.fst,unit_norm E.fst E.left_norm,sub_smul,one_smul,sub_add_sub_cancel] at h₁
  linarith


end Corner.Orientation
