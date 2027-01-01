module
public import Resonant.Passage.Iterate

@[expose] public noncomputable section
namespace Corner.Passage
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}


def low (v : Normal) := Real.sqrt (v.a/2)
def high (v : Normal) := Real.sqrt (2*v.a)
def gap (v : Normal) (M : Cylinder) := M.ρ * low v
def span (v : Normal) (M : Cylinder) := M.ρ * (2 * high v + 1)

lemma pos_low (ha : 0 < v.a) : 0 < low v := Real.sqrt_pos.mpr (half_pos ha)
lemma pos_gap (ha : 0 < v.a) (hρ : 0 < M.ρ) : 0 < gap v M := mul_pos hρ (pos_low ha)
lemma pos_span (v : Normal) (hρ : 0 < M.ρ) : 0 < span v M := by
  unfold span high
  positivity

lemma interval (hρ : 0 < M.ρ) (hh : 0 < h)
    (hn : |bulk v M h n| ≤ v.a/2) : meridianK M h n ∈ Icc (low v) (high v) := by
  have hp : 0 ≤ meridianK M h n := by unfold meridianK; positivity
  unfold bulk at hn
  refine ⟨Real.sqrt_le_iff.mpr ⟨hp,?_⟩,Real.le_sqrt_of_sq_le ?_⟩ <;>
    linarith only [abs_le.mp hn]

lemma prev (M : Cylinder) (h : ℝ) (hn : n ≠ 0) :
    meridianK M h (n-1) = meridianK M h n - h*M.ρ := by
  simp [meridianK,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn),mul_sub]

lemma next (M : Cylinder) (h : ℝ) (n : ℕ) :
    meridianK M h (n+1) = meridianK M h n + h*M.ρ := by
  simp [meridianK,mul_add]

lemma around (ha : 0 < v.a) (hρ : 0 < M.ρ) (hh : 0 < h)
    (he : h*M.ρ ≤ 1) (hb : b ≤ v.a/2) :
    Around (bulk v M h) b (h * gap v M) (h * span v M) := by
  intro n hn
  obtain ⟨hl,hu⟩ := interval hρ hh (hn.trans hb)
  have hp := mul_pos hh hρ
  have hz : n ≠ 0 := by
    intro heq
    have hk := (pos_low ha).trans_le hl
    simp [meridianK,heq] at hk
  have hr : 0 ≤ meridianK M h (n-1) := by unfold meridianK; positivity
  rw [prev _ _ hz] at hr
  have h₁ := mul_le_mul_of_nonneg_left hl hp.le
  have h₂ := mul_le_mul_of_nonneg_left hu hp.le
  have h₃ := mul_nonneg hp.le hr
  have h₄ := mul_le_mul_of_nonneg_left he hp.le
  have h₅ := mul_pos hh (pos_gap ha hρ)
  refine ⟨hz,?_⟩
  have hprev : h * gap v M ≤ bulk v M h n - bulk v M h (n-1) ∧
      bulk v M h n - bulk v M h (n-1) ≤ h * span v M := by
    rw [bulk,bulk,prev _ _ hz,gap,span]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,hp,sq_nonneg (h*M.ρ)]
  have hnext : h * gap v M ≤ bulk v M h (n+1) - bulk v M h n ∧
      bulk v M h (n+1) - bulk v M h n ≤ h * span v M := by
    rw [bulk,bulk,next,gap,span]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,sq_nonneg (h*M.ρ)]
  refine ⟨hprev.1,hnext.1,abs_le.mpr ?_,abs_le.mpr ?_⟩ <;> constructor <;>
    linarith only [hprev.1,hprev.2,hnext.1,hnext.2,h₅,le_abs_self (bulk v M h n),
      neg_le_abs (bulk v M h n)]


end Corner.Passage
