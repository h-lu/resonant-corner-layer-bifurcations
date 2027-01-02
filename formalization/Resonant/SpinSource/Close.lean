module
public import Resonant.SpinSource.Diff

@[expose] public noncomputable section
namespace Corner.SpinSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
open Strip (Plane)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor across inside band)
open SpinMoment (lag)
open ShapeStrip (Block)
open SlowSource (rhs partner)
open PoleSource (Pair Sources formula at_zero profile_bound gate_bound gate_off envelope controlled
  restore unit_of_frame)
open ShapeFrame (waves)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
  {P : Revolution} {G : Block v P} {x y z s : ℝ} {f g u w : Wave}

lemma source_at (ha : 0 < A) (hb : 0 < B) (hi : Strip.Valid M h) (hj : Strip.Valid M t)
    (hm : ∀ z a, Pair (multiplier M h z a) (multiplier M t z a) (lag h t) A)
    (hu : PoleSource.Unit (ψ h n m)) (hw : PoleSource.Unit (ψ t n m))
    (he : ∀ z a, Pair (ψ h n m z a) (ψ t n m z a) (lag h t) B) :
    SpinMoment.SourceAt M ψ n m h t (6*A*(2*B)) := by
  refine ⟨hu.rapid,hw.rapid,?_⟩
  intro α β hα hβ τ
  have hf := mix hα hβ he
  have h₁ := bound τ hi (two hu hα hβ) (fun z a => (hm z a).left) (fun z a => (hf z a).left)
  have h₂ := bound τ hj (two hw hα hβ) (fun z a => (hm z a).right) (fun z a => (hf z a).right)
  have ht : A*(2*B)*2 ≤ 6*A*(2*B) := by nlinarith
  exact ⟨h₁.1,h₂.1,h₁.2.trans ht,h₂.2.trans ht,
    source_diff τ hi hj (two hu hα hβ) (two hw hα hβ) hm hf⟩

lemma close (hx : x ∈ interior G.K) (hd : SeparateDegrees v (G.Y x))
    (H : Hit R (G.levels x) N D) (E : Anchor R (G.levels x) N D W) :
    SpinCenter.Close R v (G.Y x) (waves G x) N D W := by
  obtain ⟨S,hs⟩ := Meridian.scale G.cal.1
  obtain ⟨A,hA,ha⟩ := multiplier_pair hx E
  obtain ⟨B,hB,hb⟩ := waves_pair hx H E
  have hC : 0 < 6*A*(2*B) := by positivity
  have ht := SpinForm.stable hs hx G.cal (G.torus (interior_subset hx)).2.1 (ShapeExpansion.waves hx)
    hd H E hC
  refine SpinMoment.close E S hC (by unfold SpinForm.price; linarith [G.cal.a_pos]) ht ?_
  filter_upwards [ha,hb,ht] with i hm hw hi
  exact source_at hA hB hi.left.valid hi.right.valid hm hw.1 hw.2.1 hw.2.2

lemma high (hx : x ∈ interior G.K) (hd : SeparateDegrees v (G.Y x))
    (hi : Interaction v (G.Y x) (G.levels x) (waves G x)) :
    SpinZero.HighReady v (G.Y x) (G.levels x) := by
  have hm := G.torus (interior_subset hx)
  intro ι R _ N D H
  exact SpinCenter.high G.cal hm.1 hm.2.1 (ShapeExpansion.waves hx) hd hi
    (fun _ _ _ _ _ H E => close hx hd H E) R N D H

end Corner.SpinSource
