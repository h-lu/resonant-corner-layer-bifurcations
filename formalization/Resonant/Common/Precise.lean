module
public import Resonant.Common.Rectangle
public import Resonant.Branches.Local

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

theorem spectral (B : Base N) (hv : Calibrated v) (hD : Label B.d D)
    (hh : Down H) (hL : 0 < L) (A : ℝ) (hc : ControlAt (batch B v D hh L A) stage K)
    (hs : SizeAt (batch B v D hh L A) stage K) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ β : ℝ in atTop, ∀ᶠ s : ℝ in atTop,
      ∀ F : Series B v D H L A, ∀ c, F.Fast c →
      ∀ᶠ i in atTop, ∃ φ W, SpectralStrip F.base F.U (H i) (F.J i) L A c K T s β φ W := by
  filter_upwards [strips B hv hD hh hL A hc hs,small_profiles hs L] with T hr ht
  filter_upwards [ScalarModel.domains hc T L] with β hb
  filter_upwards [hr,(each_window B v D hh L A).mp (hb.and ht)] with s hr hg F c hc
  filter_upwards [hr F c hc,hg F] with i hi ht
  obtain ⟨φ,W,hr⟩ := hi
  exact ⟨φ,W,hr,fun t h => (ht t h).1,fun t h => (ht t h).2⟩

theorem curved (B : Base N) (hv : Calibrated v) (hD : Label B.d D)
    (hh : Down H) (hL : 0 < L) (A : ℝ) :
    ∀ᶠ K : ℝ in atTop, ControlAt (batch B v D hh L A) stage K ∧
      SizeAt (batch B v D hh L A) stage K ∧
      ∀ᶠ T : ℝ in atTop, ∀ᶠ β : ℝ in atTop, ∀ᶠ s : ℝ in atTop,
        ∀ F : Series B v D H L A, ∀ c, F.Fast c →
        ∀ᶠ i in atTop, ∃ φ W, Curved F.base F.U (H i) (F.J i) L A c K T s β (H i^(2:ℝ)) φ W := by
  have he := estimates B hv hD hh L A
  filter_upwards [he.powers,he.accuracy 2,he.curvature ScalarModel.principal 2,
    he.curvature ScalarModel.principal_unit 2] with K hk ha hc hn
  refine ⟨hk.1,hk.2,?_⟩
  filter_upwards [spectral B hv hD hh hL A hk.1 hk.2] with T hT
  filter_upwards [hT] with β hb
  filter_upwards [hb,(each_window B v D hh L A).mp (ha.and (hc.and hn))] with s hr hg F c hc
  filter_upwards [hr F c hc,hg F] with i hi ht
  obtain ⟨φ,W,hr⟩ := hi
  refine ⟨φ,W,⟨hr,fun t h => (ht t h).1⟩,fun t h => ⟨(ht t h).2.1,?_⟩⟩
  rw [← measured_unit F.base F.U H F.J K i φ W]
  exact (ht t h).2.2

lemma at_zero {f : ι → Line} (hi : Initial (narrow R) Prod.snd (fun i => f i.1)) :
    Cost R true (fun i => f i 0) ∧ Cost R true (fun i => deriv (f i) 0) := by
  have hz : Tendsto (fun i => (i,(0:ℝ))) R.l (narrow R).l := by
    intro s hs
    obtain ⟨q,hq⟩ := (narrow_iff.mp (show ∀ᶠ i in (narrow R).l, i ∈ s from hs)).exists
    change ∀ᶠ i in R.l, (i,(0:ℝ)) ∈ s
    filter_upwards [boxes_iff.mp hq,R.pos] with i hi hp
    exact hi 0 (abs_zero.le.trans (Real.rpow_nonneg hp.le _))
  exact ⟨pull hi.1 hz (fun _ => rfl),pull hi.2 hz (fun _ => rfl)⟩

end Corner.Common
