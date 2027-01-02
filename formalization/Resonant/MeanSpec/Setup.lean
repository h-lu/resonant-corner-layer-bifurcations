module
public import Resonant.MeanSpec.Core

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}

def Compatible (d : Data N) (S : Set (Field N)) := ∀ p ∈ S, Neumann d (p - d.p)

structure Setup (v : Normal) (B : Base N) (S : Set (Field N)) (D : Set (E N)) (Λ : Refs N)
    (a : ℝ) : Prop extends Sheet v B.d S D Λ where
  normal : Calibrated v
  boundary : Compatible B.d S
  pos : 0 < a
  small : a ≤ 1/2
  low : ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x ∈ B.d.closed,
    zR B.d D Λ p h x ≤ 4*a → x ∈ Locality.strip B.d D (c*h)

lemma setup (J : Sheet v B.d S D Λ) (hv : Calibrated v) (hs : Compatible B.d S) :
    ∃ a, Setup v B S D Λ a := by
  obtain ⟨b,hb,c,hc,he⟩ := low_region J hv
  refine ⟨min (b/4) (1/2),J,hv,hs,by positivity,min_le_right ..,c,hc,?_⟩
  filter_upwards [he] with t ht p hp x hx hl
  exact ht p hp x hx (hl.trans (by linarith [min_le_left (b/4) ((1:ℝ)/2)]))

lemma Setup.lower (H : Setup v B S D Λ a) (hb : 0 < b) (hle : b ≤ a) : Setup v B S D Λ b := by
  obtain ⟨c,hc,he⟩ := H.low
  refine ⟨H.toSheet,H.normal,H.boundary,hb,hle.trans H.small,c,hc,?_⟩
  filter_upwards [he] with t ht p hp x hx hl
  exact ht p hp x hx (hl.trans (by linarith))

def shift (d : Data N) (p u : Field N) := u - (p - d.p)

def Chosen (d : Data N) (D : Set (E N)) (Λ : Refs N) (δ : Line) (h : ℝ) (p u : Field N) :=
  u = baseR d D Λ p h ∨
    (Solves (d.mean p) h u ∧ SupLE d (u - baseR d D Λ p h) (h*|δ h|))

lemma representative (hu : ComparisonField (d.mean p) D (baseR d D Λ p) h (δ h) u) :
    ∃ g, Chosen d D Λ δ h p g ∧ Same d u g := by
  rcases hu with h|⟨h,_,h'⟩
  · exact ⟨_,Or.inl rfl,h⟩
  exact ⟨u,Or.inr ⟨h,h'⟩,fun _ _ => rfl⟩

def adjustedField (B : Base N) (P F : ι → Field N) (i : ι) : Family N :=
  fun _ => shift B.d (P i) (F i)

structure Trial (R : Regime ι) (v : Normal) (B : Base N) (S : Set (Field N)) (D : Set (E N))
    (Λ : Refs N) (a : ℝ) (δ : Line) (P F : ι → Field N) : Prop where
  setup : Setup v B S D Λ a
  flat : Flat δ
  picks : ∀ᶠ i in R.l, P i ∈ S
  chosen : ∀ᶠ i in R.l, Chosen B.d D Λ δ (R.h i) (P i) (F i)

lemma Trial.across (H : Trial R v B S D Λ a δ P F) {κ : Type} (T : ι → Set κ) :
    Trial (RankOne.across R T) v B S D Λ a δ (P ∘ Prod.fst) (F ∘ Prod.fst) :=
  ⟨H.setup,H.flat,(RankOne.range_fst R T).eventually H.picks,
    (RankOne.range_fst R T).eventually H.chosen⟩


end Corner.MeanSpec
