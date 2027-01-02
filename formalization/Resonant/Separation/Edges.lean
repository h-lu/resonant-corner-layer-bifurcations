module
public import Resonant.Directional.Oriented

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}
open Directional Corner.Germ
variable {P W : ℝ}

def Edges (G : Line) (r : ℝ) :=
  0 < G (-r) ∧ 0 < G r ∧ ∃ x, |x| < r ∧ G x < G (-r) ∧ G x < G r

lemma edge_square {Y : Line} {r m : ℝ} (hr : 0 < r)
    (hY : StrictMonoOn Y (Icc (-r) r))
    (inv : ∀ y, y^2 = -m → ∃ x, |x| < r ∧ Y x = y) :
    0 < m + Y (-r)^2 ∧ 0 < m + Y r^2 := by
  by_cases h : 0 < m
  · exact ⟨by positivity,by positivity⟩
  have h₁ := Real.sq_sqrt (neg_nonneg.mpr (le_of_not_gt h))
  obtain ⟨x,hx,he⟩ := inv (-Real.sqrt (-m)) ((neg_sq _).trans h₁)
  obtain ⟨y,hy,hf⟩ := inv _ h₁
  have hl := (hY (left_mem_Icc.mpr (neg_le_self hr.le)) (abs_le.mp hx.le) (abs_lt.mp hx).1).trans_eq he
  have hu := hf.symm.trans_lt (hY (abs_le.mp hy.le) (right_mem_Icc.mpr (neg_le_self hr.le))
    (abs_lt.mp hy).2)
  have ht := Real.sqrt_nonneg (-m)
  have h₂ := pow_lt_pow_left₀ (show Real.sqrt (-m) < -Y (-r) by linarith) ht (by decide : 2 ≠ 0)
  have h₃ := pow_lt_pow_left₀ hu ht (by decide : 2 ≠ 0)
  rw [neg_sq] at h₂
  exact ⟨by linarith,by linarith⟩

lemma edges {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : A × ℝ → ℝ} {m : Morse F} {u : A} {a s r M : ℝ} {G : Line}
    (h : m.Strip u a s r (fun x => M * G x)) (hm : 0 < M) :
    Edges G r := by
  have hr := (abs_nonneg _).trans_lt h.interior
  obtain ⟨hl,hu⟩ := edge_square (m := m.bottom u s) hr
    (rising (fun x hx => (h.direct x hx).derivative h.horizontal h.vertical))
    (fun _ hy => ⟨_,(h.back_root hy).1,(h.back_root hy).2.2⟩)
  have h₁ : |-r| ≤ r := (abs_neg r).trans_le (abs_of_pos hr).le
  have h₂ := (abs_of_pos hr).le
  rw [← h.square h₁] at hl
  rw [← h.square h₂] at hu
  obtain ⟨x,hx,hg,ht⟩ := h.unique_min
  refine ⟨pos_of_mul_pos_right hl hm.le,pos_of_mul_pos_right hu hm.le,x,hx,
    (mul_lt_mul_iff_right₀ hm).mp ?_,(mul_lt_mul_iff_right₀ hm).mp ?_⟩
  · exact hg.trans_lt (ht _ h₁ (abs_lt.mp hx).1.ne)
  · exact hg.trans_lt (ht _ h₂ (abs_lt.mp hx).2.ne')
end Corner.Separation
