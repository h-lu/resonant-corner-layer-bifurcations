module
public import Resonant.ShellMoment.Power

@[expose] public noncomputable section
namespace Corner.ShellMoment
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k l : ℕ} {v : Normal} {d : Data N} {R U : Family N}
  {a b c s r t h C M B : ℝ} {x : E N} {ψ f g : Field N}
open Counting

lemma scalar (hc : 0 < c) (hC : 0 < C) (hB : 0 ≤ B) (ha : a ≤ 1)
    (hz : c * (1+|s|) - C ≤ t) (k : ℕ) :
    (1+a) * (amp k s)^2 ≤ (t-B) * (amp k s)^2 +
      (2+C+B) * (amp k ((2+C+B)/c))^2 := by
  by_cases he : (2+C+B)/c ≤ |s|
  · rw [div_le_iff₀ hc] at he
    exact (mul_le_mul_of_nonneg_right (by linarith : 1+a ≤ t-B) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  have ht : 1+a-(t-B) ≤ 2+C+B := by
    have hp : 0 ≤ c * (1+|s|) := by positivity
    linarith
  have hm : amp k s ^ 2 ≤ amp k ((2+C+B)/c) ^ 2 := by
    have hs : |s| ≤ (2+C+B)/c := le_of_not_ge he
    unfold amp
    rw [← _root_.sq_abs s]
    gcongr
  have hh := (mul_le_mul_of_nonneg_right ht (sq_nonneg (amp k s))).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  linarith

def Bounded (d : Data N) (U : Family N) (h : ℝ) (k : ℕ) (M : ℝ) :=
  ∀ a ψ, Mode d h (U h) a ψ → a ≤ 1 →
    (∫ x in d.Ω, (probe d h k x * ψ x)^2) ≤ M

lemma bound (hl : Lower d U c C h) (hb : ∀ x ∈ d.closed, ‖gradient d.q x‖ ≤ B) (k : ℕ) :
    Bounded d U h k ((2+C+((k:ℝ)*B)^2) * (amp k ((2+C+((k:ℝ)*B)^2)/c))^2) := by
  intro a ψ hm ha
  have hf := probe_reg hl.geom h k
  refine test_integral hl hm hf _ (fun x hx => ?_)
  have ht : c * (1+|stretch d h x|) - C ≤ Z d U h x := by
    rw [stretch,abs_div,abs_of_pos hl.pos]
    exact hl.low x hx
  have hk := scalar hl.small hl.large (sq_nonneg ((k:ℝ)*B)) ha ht k
  have hj := lower (U := U) hf hm.1 hx (power_grad hl.geom hl.pos hx (hb x hx) k)
  rw [mul_pow] at hj ⊢
  unfold probe at hj ⊢
  simp only [Function.comp_apply] at hj ⊢
  linarith only [hj,mul_le_mul_of_nonneg_right hk (sq_nonneg (ψ x))]

theorem uniform (hd : Geometry d) (hs : SmoothN d U) (hw : Weights d U) (k : ℕ) :
    ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Bounded d U h k M := by
  obtain ⟨c,hc,C,hC,he⟩ := Counting.lower hd hs hw
  obtain ⟨B,hB,hb⟩ := gap_grad hd
  exact ⟨_,mul_pos (by positivity) (sq_pos_of_pos (amp_pos k _)),
    he.mono (fun _ hl => bound hl hb k)⟩

end Corner.ShellMoment
