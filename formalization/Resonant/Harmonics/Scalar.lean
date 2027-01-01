module
public import Resonant.Falloff.Inverse
public import Resonant.Ripple.Radial

@[expose] public noncomputable section
namespace Corner.Harmonics
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}


def Scalar (d : ℝ → ℂ) := ∀ k > (0:ℝ), ContDiffAt ℝ ∞ d k

namespace Scalar

lemma const (a : ℂ) : Scalar (fun _ => a) := fun _ _ => contDiffAt_const

lemma add (hd : Scalar d) (he : Scalar e) : Scalar (d+e) :=
  fun _ h => (hd _ h).add (he _ h)

lemma mul (hd : Scalar d) (he : Scalar e) : Scalar (d*e) :=
  fun _ h => (hd _ h).mul (he _ h)

lemma neg (hd : Scalar d) : Scalar (-d) := fun _ h => (hd _ h).neg

lemma sub (hd : Scalar d) (he : Scalar e) : Scalar (d-e) :=
  fun _ h => (hd _ h).sub (he _ h)

lemma inv (hd : Scalar d) (h₀ : ∀ k > (0:ℝ), d k ≠ 0) : Scalar d⁻¹ :=
  fun _ h => (hd _ h).inv (h₀ _ h)

lemma star (hd : Scalar d) : Scalar (fun k => conj (d k)) :=
  fun _ h => Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (hd _ h)

lemma real (hd : Scalar d) : Scalar (fun k => ((d k).re : ℂ)) :=
  fun _ h => Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (Complex.reCLM.contDiff.contDiffAt.comp _ (hd _ h))

lemma bounded (hd : Scalar d) {a b : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ k ∈ Icc a b, ‖d k‖ ≤ C := by
  have h : ContinuousOn d (Icc a b) :=
    fun k hk => (hd k (ha.trans_le hk.1)).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨|A|+1,by positivity,fun k hk => (hA k hk).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

end Scalar

def momentum (k : ℝ) := if 0 < k then k else 1

lemma positive (k : ℝ) : 0 < momentum k := by unfold momentum; split <;> first | assumption | exact one_pos

lemma regular : Scalar (fun k => (momentum k:ℂ)) := by
  intro k hk
  apply Complex.ofRealCLM.contDiff.contDiffAt.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hk] with t ht
  simp [momentum,ht]


end Corner.Harmonics
