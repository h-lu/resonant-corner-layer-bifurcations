module
public import Resonant.Common.Tests
public import Resonant.Common.Band

@[expose] public noncomputable section
namespace Corner.Common
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Crossing Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {p u w : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ K T β ε : ℝ}
  {ι κ : Type} {R : Regime ι} {H : ℕ → ℝ} {I : ℕ → ℕ} {σ : ι → ℝ} {flat : Bool}


open Mixed Corner.Germ
variable {Z : ι → Stage B}

lemma each_window (B : Base N) (v : Normal) (D : Set (E N)) (hh : Down H) (L A : ℝ)
    {P : Batch B v D H L A × ℝ → Prop} :
    (∀ᶠ i in (narrow (batch B v D hh L A)).l, P i) ↔
      ∀ᶠ s : ℝ in atTop, ∀ F : Series B v D H L A, ∀ᶠ i in atTop,
        ∀ t : ℝ, |t| ≤ H i^s → P ((F,i),t) := Iff.rfl

theorem rectangles (B : Base N) (hv : Calibrated v) (hD : Label B.d D)
    (hh : Down H) (hL : 0 < L) (A : ℝ) (hs : SizeAt (batch B v D hh L A) stage K) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ s : ℝ in atTop, ∀ F : Series B v D H L A, ∀ c, F.Fast c →
      ∀ᶠ i in atTop, ∃ φ W, Rectangle F.base F.U (H i) (F.J i) L A c (4*K) T s φ W := by
  have he := estimates B hv hD hh L A
  obtain ⟨T₀,ht⟩ := (he.larger hs).exists
  obtain ⟨p₀,hp,hq⟩ := ((each_window B v D hh L A).mp ht |>.and (eventually_gt_atTop 1)).exists
  filter_upwards [eventually_gt_atTop T₀] with T ht'
  filter_upwards [eventually_gt_atTop p₀,common_bands B hv hD hh hL A] with s hs hb F c hc
  obtain ⟨ε,hε,hint⟩ := Crossing.interval F.base F.ref.1
  filter_upwards [hp F,hb F c hc,shorter hh hs,shorter hh ht',shorter hh hq,
    Series.down_one hh (Ioo_mem_nhdsGT hε)] with i hi hf hr hu hq hi'
  obtain ⟨φ,hφ⟩ := hf
  rw [Real.rpow_one] at hq
  obtain ⟨W,hW⟩ := rectangle (s := H i^(4*K)) hint hφ.band hr hu
    (fun t ht => ⟨hi' _ (ht.trans hq.le),hi t ht⟩)
  exact ⟨φ,W,hφ,hW⟩

theorem strips (B : Base N) (hv : Calibrated v) (hD : Label B.d D)
    (hh : Down H) (hL : 0 < L) (A : ℝ) (hc : ControlAt (batch B v D hh L A) stage K)
    (hs : SizeAt (batch B v D hh L A) stage K) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ s : ℝ in atTop, ∀ F : Series B v D H L A, ∀ c, F.Fast c →
      ∀ᶠ i in atTop, ∃ φ W, RealStrip F.base F.U (H i) (F.J i) L A c K T s φ W := by
  have he := estimates B hv hD hh L A
  filter_upwards [rectangles B hv hD hh hL A hs,he.tests hc] with T hr ht
  filter_upwards [hr,(each_window B v D hh L A).mp (ht.and (he.smooth K))] with s hr hg F c hc
  filter_upwards [hr F c hc,hg F] with i hi ht
  obtain ⟨φ,W,hr⟩ := hi
  exact ⟨φ,W,hr,fun t h => (ht t h).2,fun t h => (ht t h).1⟩

end Corner.Common
