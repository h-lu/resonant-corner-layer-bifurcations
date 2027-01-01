module
public import Resonant.Shear.Exterior
public import Resonant.LogMask.Scalar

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

lemma inverse (R : Regime ι) (c : ℝ) :
    Cost R false (fun i => (c * R.h i * Rlog (R.h i))⁻¹) := by
  have hl : Cost R false (fun i => (Rlog (R.h i))⁻¹) := by
    refine DirectTransfer.constant_rate (S := 1) ?_
    filter_upwards [(Shear.large.comp R.down).eventually (eventually_ge_atTop 1)] with i hi
    change 1 ≤ Rlog (R.h i) at hi
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hi
  have hh : Cost R false (fun i => (R.h i)⁻¹) := by simpa using RankOne.inv_power R 1
  simpa only [mul_inv_rev] using hl.mul (hh.mul (Cost.const R c⁻¹))

lemma gate_compact (hc : RefBuild.Gate χ (1/2) 1) : tsupport χ ⊆ Icc (-1) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro z hz
  exact abs_le.mp (le_of_not_ge fun h => hz (hc.out z h))

def gate (χ : Line) (f g : Field N) (r : ℝ) := apply χ r⁻¹ f * apply χ r⁻¹ g

lemma gate_smooth (hc : RefBuild.Gate χ (1/2) 1)
    (hf : Smooth d.closed f) (hg : Smooth d.closed g) (r : ℝ) :
    Smooth d.closed (gate χ f g r) :=
  fun _ hx => (smooth hc.reg hf _ _ hx).mul (smooth hc.reg hg _ _ hx)

lemma gate_bound (hc : RefBuild.Gate χ (1/2) 1) (f g : Field N) (r : ℝ) (x : E N) :
    gate χ f g r x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (hc.lo _) (hc.lo _),(mul_le_of_le_one_right (hc.lo _) (hc.hi _)).trans (hc.hi _)⟩

lemma gate_on (hc : RefBuild.Gate χ (1/2) 1) (hr : 0 < r)
    (hf : |f x| ≤ r/2) (hg : |g x| ≤ r/2) : gate χ f g r x = 1 := by
  have he (t : ℝ) (ht : |t| ≤ r/2) : χ (r⁻¹*t) = 1 := by
    apply hc.on
    rw [abs_mul,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr]
    linarith
  simp [gate,apply,he _ hf,he _ hg]

lemma gate_off (hc : RefBuild.Gate χ (1/2) 1) (hr : 0 < r)
    (hf : r ≤ |f x| ∨ r ≤ |g x|) : gate χ f g r x = 0 := by
  have he (t : ℝ) (ht : r ≤ |t|) : χ (r⁻¹*t) = 0 := by
    apply hc.out
    rw [abs_mul,abs_inv,abs_of_pos hr,le_inv_mul_iff₀ hr,mul_one]
    exact ht
  rcases hf with h|h <;> simp [gate,apply,he _ h]

lemma gate_jets (hc : RefBuild.Gate χ (1/2) 1) (hf : Smooth B.d.closed f)
    (hg : Smooth B.d.closed g) (R : Regime ι) (c : ℝ) (n : ℕ) :
    Jets R false n (fun i => Away.trace B (gate χ f g (c * R.h i * Rlog (R.h i)))) := by
  have ht := gate_compact hc
  refine ((jets hc.reg ht hf (inverse R c) n).mul (jets hc.reg ht hg (inverse R c) n)).congr
    (Eventually.of_forall fun i => ?_)
  ext x
  rw [ContinuousMap.mul_apply,← trace_eq B (smooth hc.reg hf _),← trace_eq B (smooth hc.reg hg _),
    ← trace_eq B (gate_smooth hc hf hg _)]
  rfl

end Corner.LogMask
