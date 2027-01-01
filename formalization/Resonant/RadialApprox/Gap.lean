module
public import Resonant.RadialApprox.Projection

@[expose] public noncomputable section
namespace Corner.RadialApprox
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity
open ShellPolar ShellRadial RadialGround
open ShellInvariant ScaledLine
variable {D : Built v (0 : Field N) R} {χ η : Line} {L μ ν δ M : ℝ}
variable {C : ℝ} {V₀ : Line}
variable {κ : Line → ℝ} {d : ℝ} {l : ℕ}
open RadialGap

structure Small (C d h : ℝ) : Prop where
  pos : 0 < h
  short : h ≤ 1
  cost : 0 < C
  gap : 0 < d
  mass : C*h ≤ 1/4
  level : C*h^2 ≤ d/2
  squared : C/d^2*h^2 ≤ 1/4

lemma small (hC : 0 < C) (hd : 0 < d) : ∀ᶠ h in 𝓝[>] (0:ℝ), Small C d h := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hm : Tendsto (fun h : ℝ => C*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul C
  have hn (a : ℝ) : Tendsto (fun h : ℝ => a*h^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.pow 2).const_mul a
  filter_upwards [RefBuild.small,hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    (hn C).eventually (gt_mem_nhds (half_pos hd)),
    (hn (C/d^2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))]
    with h hh hb hb₁ hb₂
  exact ⟨hh.1,hh.2.le,hC,hd,le_of_lt hb,le_of_lt hb₁,le_of_lt hb₂⟩

lemma Quasi.below (hq : Quasi N h L V₀ w a C) (hN : 2 ≤ N)
    (hs : Small C d h) (hc : ContinuousOn V₀ band) (hf : Ground N h L V₀ μ f)
    (ha : a+d ≤ δ) : μ < δ := by
  have hl : μ * dot N w w ≤ ShellRadial.energy N h L V₀ w :=
    hf.toChannel.lower hf.pos hN hs.pos hc hq.prof
  have he := (abs_le.mp hq.shift).2
  rw [error_diag hc hq.prof] at he
  by_contra! he'
  have hm : 3/4 ≤ dot N w w := by linarith [(abs_le.mp hq.mass).1,hs.mass]
  have hh := mul_le_mul (show d ≤ μ-a by linarith) hm (by norm_num) (by linarith [hs.gap])
  linarith only [hh,hs.gap,hs.level,he,hl]

lemma Quasi.complement (hq : Quasi N h L V₀ w a C) (hN : 2 ≤ N)
    (hs : Small C d h) (hc : ContinuousOn V₀ band) (hf : Ground N h L V₀ μ f)
    (ha : a+d ≤ δ) (hb : Barrier N h L V₀ δ κ) :
    |dot N (error N h L V₀ w a) (rest N w f)| ≤ C/d*h^2 ∧
    dot N (rest N w f) (rest N w f) ≤ C/d^2*h^2 := by
  have hu := rest_prof hf.toChannel hq.prof
  have he := hb.orthogonal hN hs.pos hc hf.toUnitState (hq.below hN hs hc hf ha)
    hu (rest_orth hf.toUnitState hq.prof)
  have hm := dot_nonneg N (rest N w f)
  have ht : d * dot N (rest N w f) (rest N w f) ≤ dot N (error N h L V₀ w a) (rest N w f) := by
    rw [error_project hN hs.pos hc hf.toUnitState hq.prof]
    linarith only [he,mul_le_mul_of_nonneg_right ha hm]
  have hl := (sq_control N (error_cont hc hq.prof _ _ _ _) hu.cont hs.gap ht).trans hq.square
  have hd := hs.gap
  constructor
  · rw [abs_of_nonneg ((mul_nonneg hd.le hm).trans ht),div_mul_eq_mul_div,le_div_iff₀ hd]
    rwa [mul_comm]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hd)]
  linarith only [hl,mul_le_mul_of_nonneg_left ht hd.le]

end Corner.RadialApprox
