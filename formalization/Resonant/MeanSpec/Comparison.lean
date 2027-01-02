module
public import Resonant.MeanSpec.Speed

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

open RankOne
variable (H : Bridge R v B S D Λ a δ P Q F G)
include H

lemma Bridge.low (K : ℝ) :
    ∀ᶠ m in R.l, ∀ u w, Same B.d u (F m) → Same B.d w (G m) →
      LowClose (B.d.mean (P m)) (B.d.mean (Q m)) (R.h m) u w (a/2) (R.h m^K) := by
  filter_upwards [H.low_close K] with m he u w hu hw i hi
  obtain ⟨b,c,hb,hc,hs⟩ := he _ hi
  exact ⟨b,c,(ordered_iff hu).mpr hb,(ordered_iff hw).mpr hc,
    fun h => hs (h.trans (half_le_self H.left.setup.pos.le))⟩

lemma Bridge.simple (hb : 0 < b) (hb' : b < B.d.r₀) (hL : 0 < L) (k : ℕ) (K : ℝ) :
    ∀ᶠ m in R.l, ∀ u w, Same B.d u (F m) → Same B.d w (G m) →
      CompareSimple (B.d.mean (P m)) (B.d.mean (Q m)) (band B.d D b)
        (baseR B.d D Λ (P m)) (baseR B.d D Λ (Q m)) u w (R.h m) (a/2) L k (R.h m^K) := by
  let A := fun i => {t : ℕ × ℝ × ℝ × Field N × Field N |
    Both B.d B.d (R.h i) (field B P F i) (field B Q G i) a L t.1 t.2.1 t.2.2.1 ∧
    Mode B.d (R.h i) (field B P F i) t.2.1 t.2.2.2.1 ∧
    Mode B.d (R.h i) (field B Q G i) t.2.2.1 t.2.2.2.2}
  have H' : Aligned (RankOne.across R A) v B S D Λ a δ (P ∘ Prod.fst) (Q ∘ Prod.fst)
      (F ∘ Prod.fst) (G ∘ Prod.fst) L (fun p => p.2.1) (fun p => p.2.2.1)
      (fun p => p.2.2.2.1) (fun p => p.2.2.2.2.1) (fun p => p.2.2.2.2.2) :=
    ⟨H.across A,hL,over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)⟩
  filter_upwards [over_iff.mp ((H'.agree hb hb' k K).and (H'.speeds hb hb' K)),
    H.select hL] with m hi hs u w hu hw i l r ho ho' hl hg
  have he := hs i l r ((ordered_iff hu).mp ho) ((ordered_iff hw).mp ho') hl
    (hg.imp (separated_iff hu).mp (separated_iff hw).mp)
  refine ⟨(count_iff hu).mpr he.left.simple,(count_iff hw).mpr he.right.simple,?_⟩
  intro ψ φ hψ hφ
  have hh := hi (i,l,r,ψ,φ) ⟨he,(mode_iff hu).mp hψ,(mode_iff hw).mp hφ⟩
  exact ⟨hh.1,fun h₁ h₂ => hh.2 (fun _ hx => (hu hx).symm.trans (h₁ hx))
    (fun _ hx => (hw hx).symm.trans (h₂ hx))⟩


end Corner.MeanSpec
