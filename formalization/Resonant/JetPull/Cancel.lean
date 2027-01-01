module
public import Resonant.JetPull.Field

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
open Physical Folds Crossing Outside
variable {N : ℕ} {d e : Data N} {B : Base N} {v : Normal} {D S T : Set (E N)}
  {U V : Family N} {σ : ι → ℝ} {ξ : ι → E N}
variable {A : Line} {g : ℝ × ℝ → E N}
variable {p : ι → Space} {u : ι → Slot}


variable {L : Coeff N}

lemma error_value (hL : Expansion v d S U L) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, ∀ s : ℝ, |h*s| ≤ Real.sqrt h →
      |jetError d U L (2*(n+1)) h y s| ≤ h^n := by
  simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] using Locality.error_rate hL n 0 0

lemma value (H : Shared.Pair v d e D S T U V) (hv : Calibrated v) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ D, ∀ s : ℝ, |h*s| ≤ Real.sqrt h →
      |Corner.Z d U h (d.atR y (h*s)) - Corner.Z e V h (e.atR y (h*s))| ≤ h^n := by
  obtain ⟨L,hL⟩ := H.ref.2.2.2.1
  obtain ⟨J,hJ⟩ := H.ref'.2.2.2.1
  filter_upwards [error_value hL (n+1),error_value hJ (n+1),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with h hl hj hh y hy s hs
  rw [← H.atR hy,H.cancel hv hL hJ hy (2*(n+1+1))]
  refine (abs_sub ..).trans ((add_le_add (hl _ (H.label.1 hy) _ hs)
    (hj _ (H.label'.1 hy) _ hs)).trans ?_)
  rw [pow_succ,← mul_add]
  exact mul_le_of_le_one_right (pow_nonneg hh.1.le _) (by linarith [hh.2])

lemma Window.power (W : Window R p) (K : ℝ) :
    ∃ n : ℕ, ∀ᶠ i in R.l, timeH (R.h i) (p i).1 ^ n ≤ R.h i ^ K := by
  obtain ⟨m,hm⟩ := exists_nat_gt K
  have ht : Tendsto (fun i => (2:ℝ)^(m+1) * R.h i) R.l (𝓝 0) := by
    simpa only [mul_zero] using R.zero.const_mul ((2:ℝ)^(m+1))
  refine ⟨m+1,?_⟩
  filter_upwards [W.scale,W.down.eventually eventually_mem_nhdsWithin,R.scale,
    ht.eventually (Iic_mem_nhds one_pos)] with i hi hp hh ht
  refine (pow_le_pow_left₀ (show 0 < timeH (R.h i) (p i).1 from hp).le hi (m+1)).trans ?_
  rw [mul_pow,pow_succ' (R.h i),← mul_assoc,← Real.rpow_natCast (R.h i) m]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hh.1.le _) ht).trans
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 hm.le)

lemma flat (H : Shared.Pair v d e D S T U V) (hv : Calibrated v)
    (P : Panel d D g A) (ht : Tube R u) :
    Negligible R (fun i => ((0:ℝ),u i)) (field d U g A R - field e V g A R) := by
  intro p hp K
  have W := ht.near hp
  obtain ⟨n,hn⟩ := W.power K
  filter_upwards [hn,W.short P.scale P.cyc,W.down.eventually (value H hv n)] with i hi hs hv
  exact (hv _ (P.mem (p i).2.2) _ hs).trans hi

lemma path (H : Shared.Pair v d e D S T U V) (hv : Calibrated v)
    (P : Panel d D g A) (ht : Tube R u) (n : ℕ) :
    Path R (fun i => ((0:ℝ),u i)) true n (field d U g A R - field e V g A R) := by
  have Q : Panel e D g A := ⟨P.smooth,P.per,P.mem,P.scale,P.cyc⟩
  have hu := P.controlled hv H.left H.label H.first H.ref ht
  have hw := Q.controlled hv H.right H.label' H.second H.ref' ht
  exact upgrade (fun p hp k => (hu p hp k).sub (hw p hp k)) (flat H hv P ht) n

end Corner.JetPull
