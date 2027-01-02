module
public import Resonant.Cluster.Choose
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
def tick (move : Bool) (h t : ℝ) := if move then timeH h t else h

def Valid (β : Weight B) (U : Family N) (I : Set ℝ) (move : Bool) (h a : ℝ)
    (T : ℝ → Frame B k) (D : ℝ → MatrixR k) (t : ℝ) :=
  Selected β U (tick move h t) (ref B U (tick move h t)) I (T t) (D t) a

structure Patch (β : Weight B) (U : Family N) (R : Regime ι) (τ : ι → ℝ)
    (I : ι → Set ℝ) (move : Bool) (δ : ι → ℝ) (T : ι → ℝ → Frame B k)
    (D : ι → ℝ → MatrixR k) : Prop where
  time : Tendsto τ R.l (𝓝 0)
  near : ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (τ i), Valid β U (I i) move (R.h i) (δ i) (T i) (D i) t
  frame : ∀ n, Path R τ false n T
  block : ∀ n, Path R τ false n D
  loss : Cost R false (fun i => (δ i)⁻¹)

def Windows (β : Weight B) (U : Family N) (R : Regime ι)
    (I : ι → Set ℝ) (move : Bool) (k : ℕ) :=
  ∃ δ : ι → ℝ, ∃ T : ι → ℝ → Frame B k, ∃ D : ι → ℝ → MatrixR k,
  ∀ᶠ p in atTop, Patch β U (boxes R p) Prod.snd (fun i => I i.1) move
    (fun i => δ i.1) (fun i => T i.1) (fun i => D i.1)

lemma window_near {P : ι → ℝ → Prop} (he : ∀ᶠ i in (narrow R).l, P i.1 i.2) :
    ∀ᶠ p in atTop, ∀ᶠ i in (boxes R p).l, ∀ᶠ t in 𝓝 i.2, P i.1 t := by
  obtain ⟨p,hp⟩ := (narrow_iff.mp he).exists
  filter_upwards [eventually_gt_atTop p] with q hq
  apply boxes_iff.mpr
  filter_upwards [boxes_iff.mp hp,R.pos,R.zero.eventually (gt_mem_nhds zero_lt_one)] with i hi ha hb
  intro x hx
  have ht := hx.trans_lt (Real.rpow_lt_rpow_of_exponent_gt ha hb hq)
  exact (continuous_abs.continuousAt.eventually (gt_mem_nhds ht)).mono fun _ h => hi _ h.le

lemma Setting.fixed_windows {I : ι → Set ℝ} (E : Setting β U c) (hr : 0 < r)
    (hh : ∀ᶠ i in R.l, Static β U c (R.h i) (radius R L i) r (I i) k) :
    Windows β U R I false k := by
  obtain ⟨F,M,l,hc,he⟩ := E.fixed hr hh
  refine ⟨radius R L,fun i _ => F i,fun i _ => M i,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
  exact ⟨boxes_small R hp,((boxes_fst R p).eventually he).mono fun _ hi =>
    Eventually.of_forall fun _ => hi,fun _ => Run.fixed (boxed hc.frame p),
    fun _ => Run.fixed (boxed hc.block p),boxed (inv_power R L) p⟩


end Corner.Cluster
