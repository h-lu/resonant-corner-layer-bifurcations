module
public import Resonant.Directional.Indexed

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Turning
variable {ι : Type} {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
  {H : ℕ → ℝ} {J : ℕ → ℕ} {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N} {f : ℕ → ι → RealPath N}
  {χ₀ : ℕ → ScalarChart N} {F₀ : ℕ → ℝ → ℂ → ℂ} {K T β p L A₀ q c : ℝ}

variable {h t x : ℝ} {j : ℕ} {F : Family N} {W : FieldsW N} {χ : RealChart N}

structure Aligned (B : Base N) (U : Family N) (j : ℕ) (h t : ℝ) (χ : RealChart N) : Prop where
  freq : χ.b t = Crossing.level B U j (timeH h t)
  vec : vecD B χ t = vector B U j (timeH h t)
  pot : potD B B.d U h t = Crossing.potential B U (timeH h t)
  err : errD B B.d U h t = RankOne.err B U (timeH h t)

namespace Aligned
variable (s : Aligned B U j h t χ)
include s

lemma core (δ : ℝ) :
    parD B B.d U χ h δ t = params B U j h δ t ∧ spanD B χ δ t = spanY B U j h δ t := by
  unfold parD spanD opD massD
  rw [s.vec,s.err,s.freq,s.pot]
  exact ⟨rfl,rfl⟩

lemma same (hg : Realizes B (χ.w t x) (profile B U j (timeH h t) ((h^K)^4) x))
    (hw : Realizes B (χ.w t x) (waveD B χ t x)) :
    matchWave B B.d U χ h (h^K) t x ∧ waveD B χ t x = profile B U j (timeH h t) ((h^K)^4) x := by
  have he : waveD B χ t x = profile B U j (timeH h t) ((h^K)^4) x :=
    ContinuousMap.ext fun y => (hw _).symm.trans (hg y)
  refine ⟨?_,he⟩
  unfold matchWave opD
  rw [s.vec,s.err,s.freq,s.pot,he]
  rfl
end Aligned

namespace Fixed
variable (s : Local B U j h L A₀ c K T q β p F W)
include s

lemma local_slice (ht : |t| ≤ h^q) :
    Slice B B.d U (localChart B U j h K F W).toRealChart h L T t := by
  obtain ⟨hm,h₁,_,h₃⟩ := s.data.rect.spectrum.band.continue_mode ht
    (localChart B U j h K F W).toRealChart rfl rfl
  have he := (s.zero_graph ht).sec.reg
  exact ⟨rfl,B.ok.mean_smooth,B.ok.gap_smooth,s.size.pos,he.field.2,he.smooth,hm,h₁,h₃,
    (s.data.complete ht).smooth,s.data.minimum ht⟩

lemma alignment (ht : |t| ≤ h^q) : Aligned B U j h t (localChart B U j h K F W).toRealChart := by
  have hs := local_slice s ht
  have hg := s.zero_graph ht
  refine ⟨rfl,?_,hs.pot_eq,?_⟩
  · exact ContinuousMap.ext fun x => (hs.vec_real x).symm.trans (hg.vec x)
  · exact ContinuousMap.ext fun x => (hs.err_real x).symm.trans (hg.sec.res x)

lemma match_base (ht : |t| ≤ h^q) (hx : |x| ≤ h^T) :
    let χ := (localChart B U j h K F W).toRealChart
    matchWave B B.d U χ h (h^K) t x ∧ ‖waveD B χ t x‖ < h^L/8 := by
  intro χ
  have hr : Realizes B (χ.w t x) (profile B U j (timeH h t) ((h^K)^4) x) := by
    unfold χ localChart scalarChart finish realChart
    simp only [chart_w]
    exact (s.data.graph ht hx).rep
  have he := (alignment s ht).same hr ((local_slice s ht).wave_real hx)
  exact ⟨he.1,(congrArg norm he.2).trans_lt (s.data.small _ ht _ hx)⟩

lemma germ (ht : t ∈ timeBox h p) :
    let χ := localChart B U j h K F W
    χ.s =ᶠ[𝓝 t] (completeChart B B.d U χ.toRealChart h (h^K)).s ∧
    RankOne.continuation B U j h (h^K) =ᶠ[𝓝 t] completeLevel B B.d U χ.toRealChart h (h^K) := by
  intro χ
  unfold EventuallyEq
  rw [← eventually_and]
  filter_upwards [abs_near ((abs_le.mpr ht).trans_lt s.room)] with u hu
  obtain ⟨hp,hs⟩ := (alignment s hu).core (h^K)
  change ScalarModel.scale (params B U j h (h^K) u) = ScalarModel.scale (parD B B.d U χ.toRealChart h (h^K) u) ∧
    ScalarModel.hol (params B U j h (h^K) u) (spanY B U j h (h^K) u) =
      ScalarModel.hol (parD B B.d U χ.toRealChart h (h^K) u) (spanD B χ.toRealChart (h^K) u)
  unfold χ
  rw [hp,hs]
  exact ⟨rfl,rfl⟩

end Fixed
end Corner.Directional
