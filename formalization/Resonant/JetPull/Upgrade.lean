module
public import Resonant.JetPull.Shift

@[expose] public noncomputable section
namespace Corner.JetPull
open Set Filter Topology Metric MeasureTheory TopologicalSpace Away Mixed Isolate
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 430000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x y : X} {f : X → Y} {R : Regime ι} {a w : ι → X} {F : ι → X → Y} {G : ι → Y → Z}
  {n k : ℕ} {b : Bool} {M r h : ℝ}

/-- All derivative orders have polynomial bounds at every vanishing shift. -/
def Controlled (R : Regime ι) (a : ι → X) (F : ι → X → Y) :=
  ∀ w, Near R a w → ∀ n, Path R w false n F

def Negligible (R : Regime ι) (a : ι → X) (F : ι → X → Y) :=
  ∀ w, Near R a w → Cost R true (fun i => F i (w i))

lemma Controlled.differential (h : Controlled R a F) :
    Controlled R a (fun i => fderiv ℝ (F i)) :=
  fun w hw n => (h w hw (n+1)).differential

variable [ProperSpace X]

lemma gradient_flat (h : Controlled R a F) (he : Negligible R a F) :
    Cost R true (fun i => fderiv ℝ (F i) (a i)) := by
  have hs : ∀ᶠ i in R.l, ∀ z ∈ closedBall (a i) (R.h i), ContDiffAt ℝ ∞ (F i) z :=
    along (R := R) (R.pos.mono fun _ hp => ⟨_,mem_closedBall_self hp.le⟩)
      (fun w hw => (h _ (Near.ball hw) 0).reg)
  obtain ⟨w,hw,hv⟩ := peak (R := R) (a := a) (f := F)
    (hs.mono fun _ hi _ hz => (hi _ hz).continuousAt)
  obtain ⟨u,hu,hb⟩ := peak (R := R) (a := a) (f := fun i => second (F i))
    (hs.mono fun _ hi _ hz =>
      (((hi _ hz).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt)
  have hr := sqrt_flat (norm_cost (he w hw))
  have hc := (Cost.const R (2:ℝ)).add (norm_cost (h.differential.differential u hu 0).val)
  apply Cost.of_le (hr.mul_left hc)
  filter_upwards [R.pos,hs,hv,hb,hr 1] with i hp hs hv hb ht
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.rpow_one] at ht
  refine (gradient_bound hp (Real.sqrt_nonneg _) ht hs ?_ hb).trans (le_abs_self _)
  rwa [Real.sq_sqrt (norm_nonneg _)]

lemma differential (h : Controlled R a F) (he : Negligible R a F) :
    Negligible R a (fun i => fderiv ℝ (F i)) :=
  fun _ hw => gradient_flat (fun _ hh => h _ (hw.trans hh)) (fun _ hh => he _ (hw.trans hh))

theorem upgrade (h : Controlled R a F) (he : Negligible R a F) (n : ℕ) :
    Path R a true n F := by
  have hs := (h _ (Near.self ..) 0).reg
  have hv := he _ (Near.self ..)
  induction n generalizing Y with
  | zero => exact ⟨hs,hv⟩
  | succ n ih =>
    exact Run.of_differential hs hv
      (ih h.differential (differential h he)
        (h.differential _ (Near.self ..) 0).reg (gradient_flat h he))

end Corner.JetPull
