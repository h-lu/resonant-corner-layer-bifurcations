module
public import Resonant.ArcTest.Interpolate

@[expose] public noncomputable section
namespace Corner.ArcTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace 
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Meridian (positive)
open AngularCut AngularLimit
variable {d g φ : ℝ → ℂ} {F G : Line}
  {a b c x y z t r s l m p q ε δ C L R T : ℝ} {u : ℂ}

lemma local_zero (H : Law C d) (hC : 0 ≤ C) (ha : 0 < a) (hb : b < period)
    (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hp₀ : d p = 0) (hq₀ : d q = 0)
    (ht : C * (3*(b-a)^2) < q-p) : ∀ x ∈ Icc a b, d x = 0 := by
  have hab := hp.1.trans hp.2
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    H.1.norm.continuousOn
  have hd : ∀ x ∈ Icc a b, ‖d x‖ ≤ ‖d y‖ := fun _ hx => hm hx
  have hs : Ioo a b ⊆ {x : ℝ | (q-p)*‖d x‖ ≤ C * (3*(b-a)^2) * ‖d y‖} :=
    fun _ hx => interpolate H hC ha hb hp hq hx hp₀ hq₀ hd
  have he := closure_minimal hs (isClosed_le (continuous_const.mul H.1.norm) continuous_const)
  rw [closure_Ioo hab.ne] at he
  have hz : d y = 0 := by
    by_contra hn
    exact (mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr hn)).not_ge (he hy)
  intro x hx
  exact norm_le_zero_iff.mp (by simpa [hz] using hd _ hx)

structure Short (C r : ℝ) : Prop where
  nonneg : 0 ≤ C
  pos : 0 < r
  inside : r < period/2
  bound : 48*C*r < 1

lemma short (hC : 0 ≤ C) : ∃ r, Short C r := by
  have hi : 0 < 48*C+1 := by positivity
  obtain ⟨r,hr,ht⟩ := exists_between (lt_min (half_pos positive) (inv_pos.mpr hi))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  rw [← one_div,lt_div_iff₀ hi] at h₂
  exact ⟨r,hC,hr,h₁,by linarith⟩

lemma Short.gap (R₀ : Short C r) (h : b - a ≤ 2*r) (ha : a < b) (he : r/4 ≤ q-p) :
    C * (3*(b-a)^2) < q-p := by
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ha.le) h 2)
    (mul_nonneg R₀.nonneg (show (0:ℝ) ≤ 3 by norm_num))
  linarith only [ht,mul_lt_mul_of_pos_right R₀.bound R₀.pos,he]

def mid := period/2
def left (r : ℝ) := mid-r/2
def right (r : ℝ) := mid+r/2

lemma start (H : Law C d) (hs : Short C r) (hp : d (left r) = 0) (hq : d (right r) = 0) :
    ∀ x ∈ Icc (mid-r) (mid+r), d x = 0 := by
  have hr := hs.pos
  have hi : r < mid := hs.inside
  refine local_zero H hs.nonneg (by linarith) (by unfold mid at *; linarith) ?_ ?_ hp hq ?_
  · rw [left,mem_Ioo]; constructor <;> linarith
  · rw [right,mem_Ioo]; constructor <;> linarith
  apply hs.gap (by linarith) (by linarith)
  rw [right,left]; linarith

end Corner.ArcTest
