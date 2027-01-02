module
public import Resonant.Locality.Interpolate

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


def RegularSet (B : Base N) (R : Regime ι) (Y : ι → Field N) :=
  (∀ᶠ i in R.l, ∃ g, Smooth B.d.closed g ∧ Same B.d (Y i) g) ∧
  ∀ n, Away.Jets R false n (fun i => sample B (Y i))

lemma RegularSet.cont (h : RegularSet B R Y) :
    ∀ᶠ i in R.l, ContinuousOn (Y i) B.d.closed := by
  filter_upwards [h.1] with i hi
  obtain ⟨_,hs,he⟩ := hi
  exact ContinuousOn.congr (fun x hx => (hs x hx).continuousAt.continuousWithinAt) he

lemma RegularSet.int (h : RegularSet B R Y) :
    ∀ᶠ i in R.l, Smooth B.d.Ω (Y i) := by
  filter_upwards [h.1] with i hi
  obtain ⟨_,hs,he⟩ := hi
  exact same_smooth B.ok hs he

lemma RegularSet.flat (h : RegularSet B R Y) (h₀ : Cost R true (fun i => sample B (Y i)))
    (n : ℕ) (K : ℝ) : ∀ᶠ i in R.l, SpatialBound B.d.Ω (Y i) n (R.h i^K) := by
  obtain ⟨W,hW⟩ := get_reps h.1
  have hs := hW.mono fun _ hi => hi.1
  have he : ∀ᶠ i in R.l, Realizes B (W i) (sample B (Y i)) := by
    filter_upwards [hW,h.cont] with i hi hc x
    exact (hi.2 x.2).symm.trans (read_sample B hc x)
  have ht : FlatOnSet R (fun _ => B.d.closed) W := by
    intro k
    filter_upwards [h₀ k,he] with i hi hu x hx
    rw [hu ⟨x,hx⟩,← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans hi
  have hj := interpolate hs he ht (fun k => (h.2 k).spatial hs he) n
  filter_upwards [(hj.spatial hs he).flat K,hW] with i hi he x hx
  have he' : EqOn (Y i) (W i) B.d.Ω := he.2.mono subset_closure
  rw [((he'.eventuallyEq_of_mem (B.ok.isOpen.mem_nhds hx)).iteratedFDeriv ℝ n).eq_of_nhds]
  exact hi _ (subset_closure hx)

lemma RegularSet.mul (h : RegularSet B R Y) (hf : Smooth B.d.closed f) :
    RegularSet B R (fun i => f*Y i) := by
  constructor
  · filter_upwards [h.1] with i hi
    obtain ⟨g,hg,he⟩ := hi
    exact ⟨f*g,fun _ hx => (hf _ hx).mul (hg _ hx),fun x hx => by simp [he hx]⟩
  intro n
  have hc : ContinuousOn f B.d.closed := fun _ hx => (hf _ hx).continuousAt.continuousWithinAt
  refine ((Jets.smooth R n hf).mul (h.2 n)).congr ?_
  filter_upwards [h.cont] with i hi
  ext x
  rw [← read_sample B (hc.mul hi) x,ContinuousMap.mul_apply,← read_sample B hi x]
  rfl

lemma Wave.reg (M : Wave R v B D U F S a α Y) : RegularSet B R Y := ⟨M.smooth,M.jets⟩

end Corner.Locality
