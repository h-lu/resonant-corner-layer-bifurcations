module
public import Resonant.RadialGround.Existence

@[expose] public noncomputable section
namespace Corner.RadialGround
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}

lemma Ground.cross (hf : Ground N h L V₀ μ f) (hg : Ground N a b W₀ ν g) :
    0 < dot N f g :=
  radial_pos (hf.cont.mul hg.cont) (fun r hr =>
    mul_pos (hf.pos r (inner_band hr)) (hg.pos r (inner_band hr))) N

lemma Ground.compare (hf : Ground N h L V₀ μ f) (hg : Ground N a b W₀ ν g) (hN : 2 ≤ N)
    (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (he : ∀ r ∈ interiorR, h^2 * potential b W₀ r ≤ a^2 * potential L V₀ r + c) :
    h^2 * ν ≤ a^2 * μ + c := by
  have h₁ := op_cont hc hg.toProfile N h L
  have h₂ : ContinuousOn (a^2 • (op N h L V₀ g * f)) band :=
    continuousOn_const.smul (h₁.mul hf.cont)
  have h₃ : ContinuousOn (c • (g*f)) band := continuousOn_const.smul (hg.cont.mul hf.cont)
  have h₄ : ContinuousOn ((h^2*ν) • (g*f)) band := continuousOn_const.smul (hg.cont.mul hf.cont)
  have ht := rad_mono N h₄ (h₂.add h₃)
  have hle : (h^2*ν)*dot N g f ≤ (a^2*μ+c)*dot N g f := by
    rw [dot,← rad_smul,add_mul]
    have hu : a^2 * μ * radialInt N (g*f) =
        radialInt N (a^2 • (op N h L V₀ g * f)) := by
      rw [rad_smul,radial_symmetric hN hh hc hg.toProfile hf.toProfile,hf.pair,mul_comm f,mul_assoc]
    rw [hu,← rad_smul N c,← rad_add N h₂ h₃]
    apply ht
    intro r hr
    simp only [Pi.smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul,op]
    have hq := hg.eqn r hr
    unfold op at hq
    have hl := he r hr
    unfold potential at hl
    exact le_of_sub_nonneg (by
      have hd := mul_nonneg (sub_nonneg.mpr hl) (mul_pos
        (hg.pos r (inner_band hr)) (hf.pos r (inner_band hr))).le
      linear_combination hd - h^2 * f r * hq)
  exact le_of_mul_le_mul_right hle (hg.cross hf)

lemma Ground.shift (hf : Ground N h L V₀ μ f) (hg : Ground N h b W₀ ν g) (hN : 2 ≤ N)
    (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (he : ∀ r ∈ interiorR, potential b W₀ r ≤ potential L V₀ r + c) : ν ≤ μ + c := by
  have ht := hf.compare hg hN hh hc (c := h^2*c)
    (fun r hr => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (he r hr) (sq_nonneg _))
  rw [← mul_add] at ht
  exact le_of_mul_le_mul_left ht (by positivity)



lemma Ground.increment (hf : Ground N h L V₀ μ f) (hg : Ground N h b V₀ ν g)
    (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band) (hle : L ≤ b) :
    4/9 * (b-L) ≤ ν-μ ∧ ν-μ ≤ 4 * (b-L) := by
  constructor
  · have ht := hg.shift hf hN hh hc (c := -(4/9*(b-L))) (by
      intro r hr
      have hp := band_pos (inner_band hr)
      have hz : r^2 ≤ 9/4 := by nlinarith [hr.2]
      unfold potential
      have hl : 4/9*(b-L) ≤ (b-L)/r^2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hz)]
      rw [sub_div] at hl
      linarith)
    linarith
  have ht := hf.shift hg hN hh hc (c := 4*(b-L)) (by
    intro r hr
    have hp := band_pos (inner_band hr)
    have hz : 1/4 ≤ r^2 := by nlinarith [hr.1]
    unfold potential
    have hl : (b-L)/r^2 ≤ 4*(b-L) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hz)]
    rw [sub_div] at hl
    linarith)
  linarith

lemma Ground.degree_gap (hf : Ground N h (h^2*eigen N l) V₀ μ f)
    (hg : Ground N h (h^2*eigen N k) V₀ ν g)
    (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band) (hl : l < k) :
    4/9 * (h^2*k) ≤ ν-μ := by
  apply le_trans _ (hf.increment hg hN hh hc
    (mul_le_mul_of_nonneg_left (eigen_strict hN hl).le (sq_nonneg _))).1
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by norm_num)
  have hd : (l:ℝ)+1 ≤ k := by exact_mod_cast hl
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  unfold eigen
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show (0:ℝ) ≤ k+l+N-2 by
    linarith [Nat.cast_nonneg (α := ℝ) l]),Nat.cast_nonneg (α := ℝ) l]


end Corner.RadialGround
