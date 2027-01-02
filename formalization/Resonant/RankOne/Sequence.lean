module
public import Resonant.RankOne.Rectangle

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


variable {J : ℕ → ℕ} {p₀ P₀ : ℝ}

/-- All the centers are retained. The same ordered indices and speed
constant are used on arbitrarily short power windows. -/
structure Prepared (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ)
    (L A₀ c : ℝ) : Prop where
  down : Down H
  pos : 0 < c
  reg : SmoothN B.d U
  weights : Weights B.d U
  flat : ResidualFlat B.d U
  start : SeqFlat H (fun j => value B U (H j) (J j) 0)
  bands : ∀ᶠ p : ℝ in atTop, ∃ ψ : ℕ → Family N,
    ∀ᶠ j in atTop, SpectralBand B U (H j) (J j) L A₀ p c (ψ j)

def SizeOn (B : Base N) (U : Family N) (R : Regime ι) (τ : ι → ℝ) (I : ι → ℕ) (D : ℝ) :=
  Size R D (fun i => op B U (I i) (point R τ i))
    (fun i => vector B U (I i) (point R τ i)) (fun i => err B U (point R τ i))

def Scaled (B : Base N) (U : Family N) (hh : Down H) (J : ℕ → ℕ) (D : ℝ) :=
  SizeOn B U (regime hh) Prod.snd (fun i => J i.1) D

structure Rectangle (B : Base N) (U : Family N) (h : ℝ) (i : ℕ)
    (L A₀ c D T p : ℝ) (F : Family N) (W : ℝ × ℝ → Field N) : Prop where
  spectrum : SpectralBand B U h i L A₀ p c F
  graph : ∀ t : ℝ, |t| ≤ h^p → ∀ x : ℝ, |x| ≤ h^T → GraphPoint B U i h (h^D) F W t x

namespace Prepared
variable (hp : Prepared B U H J L A₀ c)
include hp

lemma scope : Scope B U (regime hp.down) Prod.snd (fun i => J i.1) L A₀ := by
  refine ⟨flat_zero (short_time hp.down),hp.reg,hp.weights,hp.flat,?_⟩
  apply short_iff.mpr
  filter_upwards [hp.bands] with p h
  obtain ⟨_,hh⟩ := h
  exact hh.mono fun _ hi t ht => hi.band.frame t ht

lemma scales : ∀ᶠ D : ℝ in atTop, Scaled B U hp.down J D := hp.scope.scale

lemma larger (hD : Scaled B U hp.down J D) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ H j^p →
      timeH (H j) t ∈ Ioo 0 ε ∧ Frame B U (timeH (H j) t) (J j) (H j^L) (H j^A₀) ∧
      ∀ x : ℝ, |x| ≤ H j^T → Valid B U (J j) (timeH (H j) t) (H j^D) x := by
  have h₁ := (time_down hp.scope.time).eventually (show ∀ᶠ h in 𝓝[>] (0:ℝ),
    h ∈ Ioo 0 ε from Ioo_mem_nhdsGT he)
  filter_upwards [narrow_iff.mp (Size.valid hD)] with T ht
  exact short_iff.mp (h₁.and (hp.scope.frames.and (boxes_iff.mp ht)))

lemma rectangles (hD : Scaled B U hp.down J D) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop,
      ∃ F W, Rectangle B U (H j) (J j) L A₀ c D T p F W := by
  obtain ⟨ε,he,hs⟩ := interval B hp.reg
  obtain ⟨T₀,ht⟩ := (hp.larger hD he).exists
  obtain ⟨p₀,hp'⟩ := ht.exists
  filter_upwards [eventually_gt_atTop T₀] with T ht'
  filter_upwards [eventually_gt_atTop p₀,hp.bands] with p hq hb
  obtain ⟨F,hF⟩ := hb
  filter_upwards [hp',hF,shorter hp.down hq,shorter hp.down ht'] with i hi hf hr hu
  obtain ⟨W,hW⟩ := rectangle hs hf.band hr hu hi
  exact ⟨_,W,hf,hW⟩
end Prepared

end Corner.RankOne
