module
public import Resonant.Inner.Transfer

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Prescription
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {g φ : Field N} {χ : RealChart N} {M m i j k : ℕ}
  {H L T K P a b c r t h s γ p₀ d₀ J₂ β θ C ε ρ : ℝ} {ι : Type} {R : Regime ι}
  {p : Pulses N} {A₀ : Past N} {Ξ : ℕ → Controls → ScalarChart N}
  {W : Refs N} {Y : Set (Field N)} {w : Windows} {u : Code → Controls}
  {I J : ℕ → ℕ} {F : Code → ℕ → Chart N} {G : Code → Field N}

lemma negligible (R : Regime ι) (C : ℝ) (hab : a < b) (hc : 0 < c) :
    ∀ᶠ z in R.l, C * R.h z^b ≤ c * R.h z^a := by
  have h := (R.rpow (sub_pos.mpr hab)).const_mul C
  rw [mul_zero] at h
  filter_upwards [R.pos,h.eventually (Iic_mem_nhds hc)] with i hi hz
  change C * R.h i ^ (b - a) ≤ c at hz
  rwa [Real.rpow_sub hi,← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hi _)] at hz

def contained (p : Pulses N) (d : Data N) (D : Set (E N)) (a : ℝ) (m : ℕ)
    (θ b : ℝ) (M : ℕ) (s : ℝ) :=
  ∀ᶠ z in short p.H, ∀ r, Box r → ∀ g,
    Layer (p.dataAt d r) D a m θ (moveTime p.H z) g →
      Layer (p.dataAt d r) D b M s (moveTime p.H z) g

namespace Comparison
variable (q : Comparison p d D W b M T)
include q

lemma enter (hw : UniformRecovery (cubeData p d) W) (ho : Orders m θ)
    (ht : T < m₀ m θ) (ha : 0 < a) :
    contained p d D a m θ b M 0 := by
  obtain ⟨C,_,hC⟩ := (hw m θ ho).1 a ha
  let R := Isolate.move (R := regime q.down) (flat_zero (short_time q.down))
  filter_upwards [q.into,(clock_down q.down).eventually hC,
    negligible R C (add_lt_add_right ht (1:ℝ)) one_pos] with z hz hc hv r hr g hg
  have h := (hc _ ⟨r,hr,rfl⟩ _ hg.2.1).2 D hg.1 hg.2.2
  rw [one_mul] at hv
  exact hz r hr _ hg.2.1.1 (sup_increase h hv)

lemma leave (hw : UniformRecovery (cubeData p d) W) (ho : Orders m θ) :
    ∀ᶠ a in atTop, contained p d D b M 0 a m θ := by
  filter_upwards [(hw m θ ho).2] with a ha
  obtain ⟨c,hc,h⟩ := ha
  let R := Isolate.move (R := regime q.down) (flat_zero (short_time q.down))
  let P := 1 + m₀ m θ
  filter_upwards [q.out (P+1),(clock_down q.down).eventually h,
    negligible R 1 (lt_add_one P) hc] with z hz ht hv r hr g hg
  rw [one_mul] at hv
  exact ht _ ⟨r,hr,rfl⟩ D hg.1 _ hg.2.1.1 (sup_increase (hz r hr _ hg) hv)

end Comparison

lemma inner_box (hv : w.valid) (C P : ℝ) :
    ∀ᶠ j in atTop, C*w.δ j ≤ w.H j ^ P := by
  have hh := hv.1
  obtain ⟨c,hc,h⟩ := hv.2.2.2.2.2.2.1 (max P 0 + 1) (by positivity)
  filter_upwards [h,lower_order hh (max P 0) (|C| * c) one_pos,
    hh.2.2.eventually (Iic_mem_nhds zero_lt_one)] with j hj hb hs
  rw [div_one] at hb
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans
    ((mul_assoc _ _ _).symm.le.trans (hb.trans
      (Real.rpow_le_rpow_of_exponent_ge (hh.1 j) hs (le_max_left ..))))

lemma at_inner (hv : w.valid) (hJ : StrictMono J) (hs : w.H = p.H ∘ J) (C : ℝ)
    {Q : ℕ × ℝ → Prop} (h : ∀ᶠ z in short p.H, Q z) :
    ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ C*w.δ j → Q (J j,t) := by
  obtain ⟨P,hP⟩ := (short_iff.mp h).exists
  filter_upwards [inner_box hv C P,hJ.tendsto_atTop.eventually hP] with j hj ht t h
  rw [hs] at hj
  exact ht t (h.trans hj)

end Corner.Inner
