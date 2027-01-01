module
public import Resonant.LogMask.Defect

@[expose] public noncomputable section
namespace Corner.LogMask
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster Away Isolate Locality
variable {N k n m : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {x y : E N}
    {f g u w φ : Field N} {U : Family N} {v : Normal} {β : Weight B}
    {a b c h r t s A C K L ε : ℝ} {ι : Type} {R : Regime ι}
    {Y : ι → Field N} {V : ι → X B} {ℓ : ι → ℝ}
open LogTail Outside
variable {χ : Line} {T : Collar d} {G : ι → Field N} {W : ι → X B} {δ : ι → ℝ}

variable {F : ι → Field N}
lemma defect_flat (H : Eigen R β U L ℓ Y V) (E : Setting β U (density N))
    (hG : Reps B.d R Y G) (hs : ∀ᶠ i in R.l, Smooth B.d.closed (F i))
    (ha : ∀ n, Spatial R true B.d n (fun i => F i - G i)) :
    FlatOnSet R (fun _ => B.d.Ω) (fun i => defect β U (R.h i) (ℓ i) (F i)) := by
  have hl := DirectTransfer.constant_rate (S := L)
    (H.mono fun _ hi => (Real.norm_eq_abs _).le.trans hi.2.1)
  have hh : FlatOnSet R (fun _ => B.d.Ω) (fun i => F i - G i) := by
    intro K
    filter_upwards [(ha 0).flat K] with i hi x hx
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hi x (subset_closure hx)
  have he := (flat_iff.mp hh).mul_left (potential E hl)
  have ht := (laplacian (ha 2)).mul_left (Cost.pow (onSet R B.d.Ω) 2)
  apply flat_iff.mpr
  apply (he.sub ht).congr
  apply on_iff.mpr
  filter_upwards [H,hG,hs] with i hi hg hf x hx
  exact difference hi.1 hi.2.2.1 hg.1 hg.2 hf hx

structure Localized (R : Regime ι) (β : Weight B) (U : Family N) (D : Set (E N))
    (c : ℝ) (ℓ : ι → ℝ) (Y F : ι → Field N) : Prop where
  regular : ∀ᶠ i in R.l, ContDiff ℝ ∞ (F i) ∧
    tsupport (F i) ⊆ strip B.d D (c * R.h i * Rlog (R.h i)) ∧ tsupport (F i) ⊆ B.d.Ω
  space : ∀ n, Spatial R false B.d n F
  values : FlatOnSet R (fun _ => B.d.closed) (fun i => F i - Y i)
  error : FlatOnSet R (fun _ => B.d.Ω) (fun i => defect β U (R.h i) (ℓ i) (F i))

theorem localize (E : Setting β U (density N)) (hD : Label B.d D) (hs : Safe β U D L)
    (hc : 0 < c) (hm : ∀ᶠ i in R.l, |ℓ i| ≤ L ∧
      WMode B.d U β.field (density N) (R.h i) (ℓ i) (Y i)) :
    ∃ F, Localized R β U D c ℓ Y F := by
  obtain ⟨V,G,H,hG⟩ := LogTail.represent E hm
  obtain ⟨χ,hχ⟩ := mask R hD hc
  have hr := hG.mono fun _ h => h.2
  have hg := hG.mono fun _ h => h.1
  have he : Reps B.d R Y G :=
    (hG.and H).mono fun _ h => ⟨h.1.1,h.2.2.2.2.eq h.1.2⟩
  have ht : FlatOnSet R (fun i => LogTail.exterior B.d D (c/4) (R.h i)) G := by
    intro K
    filter_upwards [he,H.flat E hD hs (by positivity : 0 < c/4) K] with i hi hh x hx
    rw [← hi.2 hx.1]
    exact hh _ hx
  have hp := hχ.flat hg hr (H.jets E) ht
  have hS : ∀ᶠ i in R.l, Smooth B.d.closed (χ i * G i) :=
    hg.mono fun i hi x hx => (hχ.smooth i x hx).mul (hi _ hx)
  refine ⟨_,hχ.regular hD hg,fun n => ?_,?_,defect_flat H E he hS hp⟩
  · apply ((hχ.jets n).mul (H.jets E n)).spatial hS
    filter_upwards [hr] with i hi x
    rw [ContinuousMap.mul_apply,Pi.mul_apply,trace_eq B (hχ.smooth i) x,hi]
  · intro K
    filter_upwards [(hp 0).flat K,he] with i hi hh x hx
    rw [Pi.sub_apply,hh.2 hx]
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Pi.sub_apply] using hi x hx

end Corner.LogMask
