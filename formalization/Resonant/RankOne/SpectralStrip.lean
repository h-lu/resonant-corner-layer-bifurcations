module
public import Resonant.RankOne.Completion

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

variable {l β Y : ℝ}

lemma physical_level (hδ : 0 < δ) (hm : 0 < mass B U i H₀ t)
    (hs : SectionAt B U i (timeH H₀ t)) (hf : ClassicalField B.d f)
    (he : Realizes B f (profile B U i (timeH H₀ t) (δ^4) x))
    (hz : ScalarModel.Valid (params B U i H₀ δ t,x/δ^5)) :
    Level B.d (timeH H₀ t) (lift U (timeH H₀ t) f)
      (spanY B U i H₀ δ t * ScalarModel.branch (params B U i H₀ δ t,x/δ^5)) := by
  have hu : Realizes B (U (timeH H₀ t)) hs.reg.spectrum.base := hs.reg.spectrum.base_eq
  exact hs.line.choose_spec.level hs.reg.potential (e := err B U (timeH H₀ t)) (x := x)
    hδ hm hz (lift_classical hs.reg.field hf) (hu.add (he.smul _))

lemma physical_only (hδ : 0 < δ) (hf : Frame B U (timeH H₀ t) i l a)
    (hg : GraphPoint B U i H₀ (δ^4) F W t x)
    (hw : ‖profile B U i (timeH H₀ t) (δ^4) x‖ ≤ l/8)
    (hz : ScalarModel.LineAt (params B U i H₀ δ t) (δ^5) (spanY B U i H₀ δ t) r l Y)
    (hx : x = inverseY B U i H₀ δ t Y) :
    let f := lift U (timeH H₀ t) (field W H₀ t x)
    let μ := ScalarModel.mu (params B U i H₀ δ t) (spanY B U i H₀ δ t) Y
    OnlyLevel B.d (timeH H₀ t) f (l/3) μ ∧ SignedInertia B.d (timeH H₀ t) f i Y := by
  subst x
  have ha := pow_pos hδ 5
  have hp : 0 < spanY B U i H₀ δ t := mul_pos hf.oriented.2 ha
  have he := physical_level hδ hf.oriented.2 hg.sec hg.classical hg.rep (hz.valid ha)
  rw [inverseY,← ScalarModel.branch_eq_at _ _ _ ha] at he
  have hu : Realizes B (U (timeH H₀ t)) hf.margin.reg.spectrum.base := hf.margin.reg.spectrum.base_eq
  have hr := perturb (alone_of_margin hf.margin) (lift_classical hf.margin.reg.field hg.classical)
    (hu.add (hg.rep.smul _)) hw he hz.bound
  exact ⟨hr.1,signed_congr hr.2 (fun h => by rw [hz.relative hp,h,zero_mul]) (hz.sign hp)⟩

structure SpectralStrip (B : Base N) (U : Family N) (h : ℝ) (i : ℕ)
    (L A₀ c K T p b : ℝ) (F : Family N) (W : ℝ × ℝ → Field N) : Prop
    extends RealStrip B U h i L A₀ c K T p F W where
  interior : ∀ t : ℝ, |t| ≤ h^p →
    ScalarModel.Interior (params B U i h (h^K) t) ((h^K)^5) (spanY B U i h (h^K) t)
      (h^T) (h^L) (h^b)
  small : ∀ t : ℝ, |t| ≤ h^p → ∀ x : ℝ, |x| ≤ h^T →
    ‖profile B U i (timeH h t) ((h^K)^4) x‖ < h^L/8

end Corner.RankOne
