module
public import Resonant.ScaledLine.Transfer

@[expose] public noncomputable section
namespace Corner.ScaledLine
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity
open ShellPolar ShellRadial RadialGround

lemma Tracks.slow (hK : IsCompact K) (hz : 0 ∈ K)
    (hf : ∀ t ∈ K, ContDiffAt ℝ 1 f t) :
    Tracks false K (fun h s => f (h*s)) (fun _ => f 0) := by
  have hl : LocallyLipschitzOn K f := by
    intro t ht
    obtain ⟨M,S,hs,hM⟩ := (hf t ht).exists_lipschitzOnWith
    exact ⟨M,S,mem_nhdsWithin_of_mem_nhds hs,hM⟩
  obtain ⟨M,hM⟩ := hl.exists_lipschitzOnWith_of_compact hK
  apply Tracks.to_const continuous_const (PolynomialGrowth.const _)
  refine ⟨_,(Major.const M.coe_nonneg).mul Major.coord,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh s hs
  have he := hM.dist_le_mul _ hs 0 hz
  rw [Real.dist_eq,dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos hh,mul_left_comm] at he
  exact he

lemma Tracks.scale (K : Set ℝ) : Tracks false K (fun h _ => h) (fun _ => 0) := by
  apply Tracks.to_const continuous_const (PolynomialGrowth.const _)
  refine ⟨_,Major.const zero_le_one,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh s _
  rw [sub_zero,abs_of_pos hh,mul_one]

def jac (N : ℕ) (h s : ℝ) : ℝ := spanR.indicator (fun t => (1+t)^(N-1)) (h*s)

lemma jac_track (N : ℕ) : Tracks false univ (jac N) (fun _ => 1) := by
  have hs : Tracks false (Icc (-(1/2)) (1/2)) (fun h s => (1+h*s)^(N-1))
      (fun _ => 1) := by
    simpa only [add_zero,one_pow] using
      Tracks.slow (f := fun t => (1+t)^(N-1)) (isCompact_Icc (a := -(1/2:ℝ)) (b := 1/2))
        (by norm_num) (fun _ _ => by fun_prop)
  have ht : Tracks false spanR (jac N) (fun _ => 1) :=
    (hs.restrict Ioo_subset_Icc_self).congr (Eventually.of_forall fun _ _ hx => indicator_of_mem hx _)
  exact ht.extend (a := 1/2) (by norm_num) Subset.rfl
    (Eventually.of_forall fun _ _ hx => indicator_of_notMem hx _)

def pull (h : ℝ) (f : Line) (s : ℝ) : ℝ := Real.sqrt h * f (1+h*s)

lemma dot_eq (N : ℕ) (hh : 0 < h) (f g : Line) :
    dot N f g = ∫ s, jac N h s * (pull h f s * pull h g s) := by
  rw [dot,radialInt,← integral_indicator measurableSet_Ioo,← Dilation.integral hh]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : h*s ∈ spanR
  · simp only [jac,indicator_of_mem hs,pull,Pi.mul_apply]
    rw [mul_mul_mul_comm (Real.sqrt h),Real.mul_self_sqrt hh.le]
    ring
  simp only [jac,indicator_of_notMem hs,mul_zero,zero_mul]

end Corner.ScaledLine
