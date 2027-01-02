module
public import Resonant.RadialApprox.Gap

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

lemma Quasi.projection (hq : Quasi N h L V₀ w a C) (hN : 2 ≤ N)
    (hs : Small C d h) (hc : ContinuousOn V₀ band) (hf : Ground N h L V₀ μ f)
    (ha : a+d ≤ δ) (hb : Barrier N h L V₀ δ κ) :
    1/2 ≤ dot N w f ^ 2 ∧ |dot N w f - 1| ≤ (C + C/d^2)*h := by
  have he := (hq.complement hN hs hc hf ha hb).2
  have hn := dot_nonneg N (rest N w f)
  rw [rest_mass hf.toUnitState hq.prof] at he hn
  obtain ⟨hm,hp⟩ := abs_le.mp hq.mass
  constructor
  · linarith only [hm,he,hs.mass,hs.squared]
  have hd : 0 ≤ dot N w f := rad_nonneg N (fun r hr =>
    mul_nonneg (hq.sign _ (inner_band hr)) (hf.pos _ (inner_band hr)).le)
  have hh : |dot N w f - 1| ≤ |dot N w f^2-1| := by
    rw [show dot N w f^2-1 = (dot N w f-1)*(dot N w f+1) by ring,abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (by
      rw [abs_of_nonneg (by linarith : 0 ≤ dot N w f + 1)]
      linarith)
  have ha' := hs.pos
  have hb' := hs.cost
  have hu : C/d^2*h^2 ≤ C/d^2*h :=
    mul_le_mul_of_nonneg_left (by nlinarith [hs.short]) (by positivity)
  exact hh.trans (abs_le.mpr ⟨by linarith only [hm,he,hu],
    by linarith only [hp,hn,show (0:ℝ) ≤ C/d^2*h by positivity]⟩)

lemma Quasi.level (hq : Quasi N h L V₀ w a C) (hN : 2 ≤ N)
    (hs : Small C d h) (hc : ContinuousOn V₀ band) (hf : Ground N h L V₀ μ f)
    (ha : a+d ≤ δ) (hb : Barrier N h L V₀ δ κ) :
    |μ-a| ≤ 2*(C+C/d)*h^2 := by
  have he := (hq.complement hN hs hc hf ha hb).1
  have hp := (hq.projection hN hs hc hf ha hb).1
  have ht := error_rest hN hs.pos hc hf.toChannel hq.prof a
  have hh : |μ-a| * dot N w f ^ 2 ≤ (C + C/d)*h^2 := by
    rw [← abs_of_nonneg (sq_nonneg (dot N w f)),← abs_mul,
      ← sub_eq_iff_eq_add'.mpr ht,add_mul]
    exact (abs_sub _ _).trans (add_le_add hq.shift he)
  linarith only [hh,mul_le_mul_of_nonneg_left hp (abs_nonneg (μ-a))]

lemma Quasi.state (hq : Quasi N h L V₀ w a C) (hN : 2 ≤ N)
    (hs : Small C d h) (hc : ContinuousOn V₀ band) (hf : Ground N h L V₀ μ f)
    (ha : a+d ≤ δ) (hb : Barrier N h L V₀ δ κ) :
    dot N (f-w) (f-w) ≤ (C/d^2 + (C+C/d^2)^2)*h^2 := by
  have he := (hq.complement hN hs hc hf ha hb).2
  rw [rest_mass hf.toUnitState hq.prof] at he
  have ht := (hq.projection hN hs hc hf ha hb).2
  have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [_root_.sq_abs,mul_pow] at ht'
  have hh := square_minus N hf.cont hq.prof.cont 1
  rw [one_smul,show dot N f f = 1 from hf.unit,dot_comm N f w] at hh
  linarith only [hh,ht',he]

end Corner.RadialApprox
