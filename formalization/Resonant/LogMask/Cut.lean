module
public import Resonant.LogMask.Mask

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
lemma Mask.regular (H : Mask R B D c F) (hD : Label B.d D)
    (hs : ∀ᶠ i in R.l, Smooth B.d.closed (G i)) :
    ∀ᶠ i in R.l, ContDiff ℝ ∞ (F i * G i) ∧
      tsupport (F i * G i) ⊆ strip B.d D (c * R.h i * Rlog (R.h i)) ∧
      tsupport (F i * G i) ⊆ B.d.Ω := by
  filter_upwards [H.support,hs,((LogTail.shrink c).comp R.down).eventually
    (gt_mem_nhds B.ok.tube.1)] with i hi hg hr
  have ht : tsupport (F i * G i) ⊆ strip B.d D (c * R.h i * Rlog (R.h i)) :=
    tsupport_mul_subset_left.trans hi
  have hu := ht.trans (strip_domain B.ok hD hr)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,ht,hu⟩
  by_cases hx : x ∈ tsupport (F i * G i)
  · have hp := subset_closure (hu hx)
    exact (H.smooth i _ hp).mul (hg _ hp)
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

lemma Mask.flat (H : Mask R B D c F)
    (hs : ∀ᶠ i in R.l, Smooth B.d.closed (G i))
    (hr : ∀ᶠ i in R.l, Reduce.Realizes B (G i) (V i))
    (hp : ∀ n, Jets R false n V)
    (ht : FlatOnSet R (fun i => LogTail.exterior B.d D (c/4) (R.h i)) G) (n : ℕ) :
    Spatial R true B.d n (fun i => F i * G i - G i) := by
  let p := fun i => Away.trace B (F i) * V i - V i
  let g := fun i => F i * G i - G i
  have hj (n : ℕ) : Jets R false n p := ((H.jets n).mul (hp n)).sub (hp n)
  have hg : ∀ᶠ i in R.l, Smooth B.d.closed (g i) :=
    hs.mono fun i hi x hx => ((H.smooth i x hx).mul (hi x hx)).sub (hi x hx)
  have he : ∀ᶠ i in R.l, Reduce.Realizes B (g i) (p i) := by
    filter_upwards [hr] with i hi x
    unfold g
    rw [Pi.sub_apply,Pi.mul_apply,trace_eq B (H.smooth i) x,hi]
    rfl
  have hh : FlatOnSet R (fun _ => B.d.closed) g := by
    intro K
    filter_upwards [ht K,H.on,R.pos] with i hi ho hh x hx
    change |F i x * G i x - G i x| ≤ _
    by_cases hx' : x ∈ strip B.d D (c/4 * R.h i * Rlog (R.h i))
    · rw [ho x hx',_root_.one_mul,sub_self,abs_zero]
      positivity
    rw [← sub_one_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [(H.bound i x).1],by linarith [(H.bound i x).2]⟩)).trans (hi _ ⟨hx,hx'⟩)
  exact (interpolate hg he hh (fun j => (hj j).spatial hg he) n).spatial hg he

end Corner.LogMask
