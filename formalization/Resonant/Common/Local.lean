module
public import Resonant.Common.Precise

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

lemma tiny {hh : Down H} {f : Batch B v D H L A → Line}
    (hi : Initial (narrow (batch B v D hh L A)) Prod.snd (fun i => f i.1))
    (F : Series B v D H L A) (hc : 0 < c) (s : ℝ) :
    ∀ᶠ i in atTop, Turning.Tiny (f (F,i)) (H i^s) c := by
  have h := at_zero (f := f) (R := batch B v D hh L A) hi
  exact Turning.tiny (m := fun i => f (F,i)) hh hc
    (Locality.seq_centers hh (fun K => each_iff.mp (h.1 K) F))
    (Locality.seq_centers hh (fun K => each_iff.mp (h.2 K) F)) s

theorem windows (B : Base N) (hv : Calibrated v) (hD : Label B.d D)
    (hh : Down H) (hL : 0 < L) (A : ℝ) :
    ∀ᶠ K : ℝ in atTop, ControlAt (batch B v D hh L A) stage K ∧
      SizeAt (batch B v D hh L A) stage K ∧
      ∀ᶠ T : ℝ in atTop, ∃ q β, ∀ᶠ s : ℝ in atTop,
        ∀ F : Series B v D H L A, ∀ c, F.Fast c →
        ∀ᶠ i in atTop, ∃ φ W, Turning.Local F.base F.U (F.J i) (H i) L A c K T q β s φ W := by
  have he := estimates B hv hD hh L A
  filter_upwards [Common.curved B hv hD hh hL A,he.initial ScalarModel.principal,
    he.initial ScalarModel.principal_unit] with K hk hm hn
  refine ⟨hk.1,hk.2.1,?_⟩
  filter_upwards [hk.2.2] with T hT
  obtain ⟨β,hb⟩ := hT.exists
  obtain ⟨q,hq⟩ := hb.exists
  refine ⟨q,β,?_⟩
  filter_upwards [eventually_gt_atTop q] with s hs F c hc
  let R := batch B v D hh L A
  have ht := tiny (f := depth stage R K (ScalarModel.form (X B)).value) hm F hc.1 s
  have ht' := tiny (f := depth stage R K ScalarModel.unitValue) hn F hc.1 s
  filter_upwards [hq F c hc,ht,ht',shorter hh hs,Turning.size hh hc.1] with i hi ht ht' hr hz
  obtain ⟨φ,W,hg⟩ := hi
  refine ⟨φ,W,hg,hz,hr,ht,?_⟩
  unfold Turning.localChart
  rw [← measured_unit F.base F.U H F.J K i φ W]
  exact ht'

end Corner.Common
