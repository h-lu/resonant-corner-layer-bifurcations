module
public import Resonant.Branches.Scalar

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

def basePath (d : Data N) (U : Family N) (χ : ScalarChart N) : RealPath N :=
  ⟨fun _ => d,fun _ => U,fun _ => χ.toRealChart⟩

lemma Local.real (s : Local B U j h L A₀ c K T q β p F W) (a : ℝ) :
    RealRectangle B.d.Ω h L A₀ T p (basePath B.d U (localChart B U j h K F W)) a := by
  refine ⟨rfl,B.ok.mean_smooth,B.ok.gap_smooth,fun t ht => ?_⟩
  have hq := (abs_le.mpr ht).trans s.room.le
  have he := (s.zero_graph hq).sec.reg
  obtain ⟨hm,h₁,h₂,h₃⟩ := s.data.rect.spectrum.band.continue_mode hq
    (localChart B U j h K F W).toRealChart rfl rfl
  exact ⟨he.field.2,he.smooth,hm,h₁,h₂,h₃,s.m_smooth (abs_le.mpr ht),s.data.minimum hq⟩

theorem fixed (B : Base N) (hv : Calibrated v) (hl : Label B.d D)
    (hu : Reference v B.d D U) (hi : Isolated B.d U H L A₀ 1) :
    ∃ T₀ > 0, ∀ M θ, Orders M θ → T₀ < m₀ M θ → ∀ᶠ A in atTop, ∀ᶠ p in atTop,
      ∃ T : ℝ, 0 < T ∧ T < m₀ M θ ∧ ∃ χ,
        ScalarSequence B.d D U H L A₀ A M θ T p χ H ∧
        (∀ᶠ i in atTop, ∀ a, RealRectangle B.d.Ω (H i) L A₀ T p (basePath B.d U (χ i)) a) ∧
        ∃ β > (0:ℝ), ∃ G : ℕ → ℝ → ℂ → ℂ, ∀ᶠ i in atTop, GraphSpectrum B.d U (H i) L T p β (χ i) (G i) := by
  obtain ⟨c,J,hp⟩ := prepare B hv hl hu hi
  obtain ⟨K,hK⟩ := (scalar_sequences hp hv hl hu).exists
  obtain ⟨T,hT,h⟩ := (hK.and (eventually_gt_atTop 0)).exists
  obtain ⟨β,⟨m,hm,hb⟩,hβ⟩ := (hT.and (eventually_gt_atTop 0)).exists
  refine ⟨m+1,by linarith,fun M θ ho h₁ => ?_⟩
  filter_upwards [hb M θ ho h₁] with A ha
  filter_upwards [ha] with p he
  obtain ⟨q,Φ,Ψ,s,hs⟩ := he
  exact ⟨T,h,by linarith,charts B U H J K Φ Ψ,hs,s.strips.mono fun _ hi => hi.real,
    β,hβ,fun i => RankOne.continuation B U (J i) (H i) (H i^K),s.spectrum⟩

end Corner.Turning
