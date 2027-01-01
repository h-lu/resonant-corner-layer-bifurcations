module
public import Resonant.WaveBounds.Points

@[expose] public noncomputable section
namespace Corner.WaveBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away GraphBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {σ : Bool} {α β : ℂ}
  {f g u w e d : Wave} {s r : List Letter} {D : Letter}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave} {X : ι → ℂ} {N : ι → ℕ}
variable {q : Point v M S L ψ c C}


lemma basis_tame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (hr : Compass.Ready v M S L ψ c C)
    {F : Point v M S L ψ c C → Wave} (σ : Bool)
    (hf : ∀ q, CMode v M q.h 0 (L q.h q.n 0 σ) (F q)) :
    Tame (regime v M S L ψ c C) F := by
  let R := regime v M S L ψ c C
  have hh : ∀ᶠ q in R.l, Doublet.BandAt v M S L c C (R.h q) :=
    Eventually.of_forall Point.band
  have ht : ∀ᶠ q in R.l, |L q.h q.n 0 σ| ≤ 3*c :=
    Eventually.of_forall fun q => GraphBounds.bound q.band q.near σ
  exact ⟨fun q => (hf q).1,GraphBounds.eigen (TubeJets.plane_coefficients hv hd hD hm R S)
    hv hm.1 (mul_nonneg (by norm_num) hr.small.le) ht hh (Eventually.of_forall hf)⟩

theorem frame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (hr : Compass.Ready v M S L ψ c C) :
    Tame (regime v M S L ψ c C) Point.wave := by
  let R := regime v M S L ψ c C
  have he := basis_tame hv hd hD hm hr (F := Point.first) false fun q => q.basis.left
  have hf := basis_tame hv hd hD hm hr (F := Point.second) true fun q => q.basis.right
  have h₁ : Cost R false (fun q => bracket q.first q.wave) :=
    Cost.of_le (Rate.const R zero_le_one) (Eventually.of_forall fun q => q.coord q.basis.left)
  have h₂ : Cost R false (fun q => bracket q.second q.wave) :=
    Cost.of_le (Rate.const R zero_le_one) (Eventually.of_forall fun q => q.coord q.basis.right)
  exact ((he.mul h₁).add (hf.mul h₂)).congr Point.eq


end Corner.WaveBounds
