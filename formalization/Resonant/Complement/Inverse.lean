module
public import Resonant.Complement.Center

@[expose] public noncomputable section
namespace Corner.Complement
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Outside.Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}

lemma fixed_source (hh : 0 < h) (hf : ClassicalField B.d f) (hu : Realizes B f u₀)
    (hp : Realizes B g a₀) (hb : Realizes B (Slow.operate g h f) b₀) :
    Isolate.Forced ((h^2)⁻¹ • a₀) u₀ ((h^2)⁻¹ • b₀) := by
  let Q := (1-(h^2)⁻¹ • a₀)*u₀+(h^2)⁻¹ • b₀
  have he : ∀ x : B.d.closed, f x - Lap f x = Q x := by
    intro x
    simp only [Q,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
      ContinuousMap.one_apply,ContinuousMap.smul_apply,smul_eq_mul,← hu x,← hp x,← hb x,Slow.operate]
    field_simp
    ring
  refine (S_original B hf Q he).trans ?_
  exact ContinuousMap.ext (fun x => hu x)

lemma invert_field (hm : LineAt h ((h^2)⁻¹ • a₀) b v₀ C)
    (hf : ClassicalField B.d f) (hu : Realizes B f u₀)
    (hp : Realizes B g a₀) (hb : Realizes B (Slow.operate g h f) b₀) :
    right h ((h^2)⁻¹ • a₀) b v₀ b₀ = remove v₀ u₀ := by
  have he := fixed_source hm.time hf hu hp hb
  apply Eq.symm
  apply hm.unique (remove_pair hm.unit _)
  rw [← map_smul]
  exact forced_sub_proj hm.line.mode.fixed he

lemma inverse_error (hm : Slice B d U Φ h L T₀ 0)
    (hf : ClassicalField B.d f) (hu : Realizes B f u₀)
    (he : Realizes B (Slow.operate (Z d U h) h f - g) z₀) (hg : Realizes B g b₀) :
    opD B d U Φ h 0 b₀ =
      remove (vecD B Φ 0) u₀ - opD B d U Φ h 0 z₀ := by
  have ht : timeH h 0 = h := by simp [timeH]
  have hp := hm.potential.represent.self_of_nhds
  have hz : Realizes B (Z d U h) (sectionAt B (fun t => Z d U (timeH h t)) 0) := by
    intro x
    simpa only [ht] using hp x
  have hs : Realizes B (Slow.operate (Z d U h) h f) (b₀ + z₀) := by
    intro x
    rw [ContinuousMap.add_apply,← he x,← hg x,Pi.sub_apply,add_sub_cancel]
  have hi : LineAt h ((h^2)⁻¹ • sectionAt B (fun t => Z d U (timeH h t)) 0)
      (Φ.b 0) (vecD B Φ 0) (3*h^L/4) := by
    simpa only [potD,ht] using hm.line_at
  have hw : opD B d U Φ h 0 (b₀ + z₀) = remove (vecD B Φ 0) u₀ := by
    rw [opD,potD,ht]
    exact invert_field hi hf hu hz hs
  rw [map_add] at hw
  exact eq_sub_of_add_eq hw


end Corner.Complement
