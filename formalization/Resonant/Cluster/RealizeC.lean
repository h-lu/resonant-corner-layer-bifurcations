module
public import Resonant.Cluster.RealBlock
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
def RealizesC (B : Base N) (f : E N → ℂ) (v : XC B) := ∀ x : B.d.closed, f x = v x

variable {f₁ f₂ : E N → ℂ} {e : Fin k → Field N}

lemma RealizesC.re (he : RealizesC B f₁ y₁) :
    Realizes B (fun x => (f₁ x).re) ((field B).re y₁) :=
  fun x => congrArg Complex.re (he x)

lemma RealizesC.im (he : RealizesC B f₁ y₁) :
    Realizes B (fun x => (f₁ x).im) ((field B).im y₁) :=
  fun x => congrArg Complex.im (he x)

lemma RealizesC.add (he : RealizesC B f₁ y₁) (hf : RealizesC B f₂ y₂) :
    RealizesC B (fun x => f₁ x + f₂ x) (y₁+y₂) :=
  fun x => congrArg₂ (· + ·) (he x) (hf x)

lemma RealizesC.sq (he : RealizesC B f₁ y₁) :
    RealizesC B (fun x => f₁ x ^ 2) (y₁^2) := by
  intro x
  simp only [ContinuousMap.pow_apply,he x]

lemma synth_re (e : Fin k → Field N) (ζ : ComplexAmp k) :
    (fun x => (complexSynth e ζ x).re) = synth e ((amp k).re ζ) := by
  funext x
  simp [synth,complexSynth,amp_re]

lemma synth_im (e : Fin k → Field N) (ζ : ComplexAmp k) :
    (fun x => (complexSynth e ζ x).im) = synth e ((amp k).im ζ) := by
  funext x
  simp [synth,complexSynth,amp_im]

lemma realize_complex (he : ∀ j, Realizes B (e j) (T (axis j))) (ζ : ComplexAmp k) :
    RealizesC B (complexSynth e ζ) ((amp k).extend (field B) T ζ) := by
  intro x
  apply Complex.ext
  · rw [← re_apply,RealForm.re_extend]
    exact (congrFun (synth_re e ζ) x).trans (synth_rep he _ x)
  · rw [← im_apply,RealForm.im_extend]
    exact (congrFun (synth_im e ζ) x).trans (synth_rep he _ x)

lemma classical_parts (he : ∀ j, ClassicalField B.d (e j))
    (hf : ClassicalField B.d (fun x => (f₁ x).re))
    (hg : ClassicalField B.d (fun x => (f₁ x).im)) (ζ : ComplexAmp k) :
    ClassicalField B.d (fun x => (complexSynth e ζ x + f₁ x).re) ∧
    ClassicalField B.d (fun x => (complexSynth e ζ x + f₁ x).im) := by
  have ha := synth_field he ((amp k).re ζ)
  have hb := synth_field he ((amp k).im ζ)
  rw [← synth_re] at ha
  rw [← synth_im] at hb
  exact ⟨plus_field ha hf,plus_field hb hg⟩


end Corner.Cluster
