module
public import Resonant.PulseRoot.Chart

@[expose] public noncomputable section
namespace Corner.PulseRoot
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}
variable {φ ψ g : Field N} {u v w : X B}
variable (s : Ready B d U χ H L T δ β c t)
include s

lemma wave_eq (hx : |x| ≤ H^T) :
    waveD B χ t x = δ^4 • ScalarModel.W (parD B d U χ H δ t,x/δ^5) := by
  have hw := s.same hx
  unfold matchWave at hw
  rw [← hw]
  exact (ScalarModel.answer_args (T := opD B d U χ H t)
    (v := vecD B χ t) (e := errD B d U H t) (x := x)
    (l := pair B (vecD B χ t)) (b := χ.b t) (M := massD B χ t) s.pos.ne').symm

lemma field (hy : |Y| ≤ H^β) :
    Realizes B (χ.w t (back B d U χ H δ t Y))
      (ScalarModel.state δ (vecD B χ t) (parD B d U χ H δ t,Y/spanD B χ δ t)) := by
  have hl := s.inside.line _ hy
  have hr := s.slice.wave_real hl.preimage.le
  have he := wave_eq s hl.preimage.le
  have hw := (hl.valid s.inside.horizontal).wave
  rw [Morse.back,mul_div_cancel_left₀ _ s.inside.horizontal.ne'] at he hw
  rw [← ScalarModel.state_eq δ (vecD B χ t)
    (parD B d U χ H δ t,Y/spanD B χ δ t) rfl rfl hw]
  rw [Morse.back,he] at hr
  exact hr

omit s in
lemma norm_same (hd : d.Ω = B.d.Ω) {f₁ f₂ g₁ g₂ : Field N}
    (h₁ : Same d f₁ g₁) (h₂ : Same d f₂ g₂) :
    norm₂ d (f₁-f₂) = norm₂ B.d (g₁-g₂) := by
  rw [norm₂,norm₂,Pairing,Pairing,← hd]
  apply congrArg Real.sqrt
  refine setIntegral_congr_fun (hd.symm ▸ B.ok.isOpen.measurableSet) ?_
  intro x hx
  simp only [Pi.sub_apply,h₁ (subset_closure hx),h₂ (subset_closure hx)]

lemma distance (ha : Accurate B d U χ H δ t ε) (hm : 0 < massD B χ 0)
    (he : χ.M₃ d 0 = massD B χ 0) (hy : Y^2 = -χ.m t) (hp : 0 ≤ Y) :
    let z := timeH H t * Y / χ.M₃ d 0
    |norm₂ d (χ.u t Y - χ.u t (-Y)) - 2*z| ≤ ε*z := by
  have hi := (inside s hy).le
  have hj : |-Y| ≤ H^β := by rwa [abs_neg]
  have hu := field s hi
  have hv := field s hj
  have hz := (ha _ (normalized s hy)).distance (2*Y/massD B χ 0) (by positivity)
    (ratio_identity (Y := Y) s.slice.positive hm s.pos)
    (div_nonneg hp s.inside.vertical.le) (vecD B χ t) (pair_one s.slice.line_at.unit)
  rw [neg_div] at hv
  dsimp only
  rw [he,norm_same s.slice.domain (lift_eq s hi) (lift_eq s hj),
    lift_distance (U := U) s.slice.time hu hv]
  exact physical_distance s.slice.time hz



lemma estimates (ha : Accurate B d U χ H δ t ε)
    (h₀ : Slice B d U χ H L T 0) :
    RootEstimates d H t L ε (completeChart B d U χ H δ) := by
  refine ⟨fun Y hy => ?_,fun hm => ?_⟩
  · have hi := (inside s hy).le
    have hl := s.inside.line _ hi
    exact ⟨level s hi,level_error (hl.relative s.inside.vertical) (ha _ (normalized s hy)).spectral,
      hl.sign s.inside.vertical⟩
  exact ⟨distance s ha h₀.positive h₀.mass_eq.symm (Real.sq_sqrt (neg_nonneg.mpr hm.le))
    (Real.sqrt_nonneg _),separation s hm⟩


end Corner.PulseRoot
