module
public import Resonant.Separation.Inner
public import Resonant.Separation.Base

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Directional
variable {ι : Type} {N : ℕ} {B : Base N} {H : ℕ → ℝ} {L A₀ T p β P W K : ℝ}
  {f : ℕ → ι → RealPath N}

lemma paths (hh : Down H) (hp : 0 < p) (hr : RealPaths B.d.Ω H L A₀ T p f) :
    Source B (indexed hh ι) L A₀ T p (Function.uncurry f) := by
  refine ⟨indexed_paths hh hp hr,fun k hk => ?_⟩
  obtain ⟨C,hc,h⟩ := hr.2.2 k hk
  exact ⟨C,hc,indexed_iff.mpr h⟩

lemma spectrum {hh : Down H} (s : Paths B (indexed hh ι) L A₀ T P (Function.uncurry f))
    (hw : T < W) (u : Room B (indexed hh ι) L A₀ K W P β (Function.uncurry f)) :
    ∃ X F, SpectralPaths H L T P β f X F := by
  let R := indexed hh ι
  let g := Function.uncurry f
  refine ⟨fun i j => chart B R g K (i,j),fun i j => Directional.level B R g K (i,j),
    ?_,fun _ he => indexed_iff.mp (u.unit he),fun k => ?_,fun k l => ?_⟩
  · apply (indexed_iff (hh := hh) (ι := ι) (P := fun i => ∀ᶠ a in 𝓝 (0:ℝ),
      (chart B R g K i a).toRealChart = (g i).graph a ∧
      GraphSpectrum ((g i).data a) ((g i).ref a) (R.h i) L T P β
        (chart B R g K i a) (Directional.level B R g K i a))).mp
    filter_upwards [s.slices,u.spectrum,R.scale] with i hi hg hs
    filter_upwards [hi,hg] with a ha hb
    exact ⟨rfl,restore (X := chart B R g K i a) (fun t ht => (ha t ht).minimum)
      (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hw.le) hb⟩
  · obtain ⟨C,hc,hb⟩ := (u.scale k).out
    exact ⟨C,hc,indexed_iff.mp hb⟩
  · obtain ⟨C,hc,hb⟩ := (u.hol k l).out
    exact ⟨C,hc,indexed_iff.mp hb⟩

theorem complete (B : Base N) (hh : Down H) (hp : 0 < p)
    (hr : RealPaths B.d.Ω H L A₀ T p f) :
    ∃ b > (0 : ℝ), ∀ᶠ P in atTop, p < P ∧ ∃ X F, SpectralPaths H L T P b f X F := by
  have s := paths (B := B) hh hp hr
  obtain ⟨b,hb,h⟩ := s.choose
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with P hP
  obtain ⟨hP,K,W,hw,hu⟩ := hP
  exact ⟨hP,spectrum (shorten s.toPaths hP.le) hw hu⟩
end Corner.Separation
