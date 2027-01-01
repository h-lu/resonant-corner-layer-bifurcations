module
public import Resonant.ModeSign.Series

@[expose] public noncomputable section
namespace Corner.ModeSign
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ModeTrial (density Moments limitB limitC)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {S : Meridian.Scale}
  {a b c r s h t x y z d l ε u w : ℝ} {J₀ : Line}

lemma at_four (hv : Calibrated v) (hJ : Moments v J₀) : 0 ≤ J₀ 0 + 3*J₀ 4 := by
  obtain ⟨ι,e,x,hl,hs⟩ := series hv hJ
  have h₀ := hs 0 le_rfl (by norm_num)
  have h₄ := hs 4 (by norm_num) (by norm_num)
  exact hasSum_le (fun i => base hv.a_pos (hl i) (x i)) hasSum_zero
    (h₀.add (h₄.mul_left 3))

lemma inner_sum (hv : Calibrated v) (hJ : Moments v J₀)
    (hs : 1/4 < s) (ht : s < 3/4) :
    0 ≤ 2*J₀ 0 + (J₀ (4*s) + J₀ (4-4*s)) := by
  obtain ⟨ι,e,x,hl,h⟩ := series hv hJ
  have h₀ := h 0 le_rfl (by norm_num)
  have h₁ := h (4*s) (by linarith) (by linarith)
  have h₂ := h (4-4*s) (by linarith) (by linarith)
  exact hasSum_le (fun i => middle hv.a_pos (hl i)
      (show 1 < 4*s by linarith) (show 1 < 4-4*s by linarith) (by ring) (x i))
    hasSum_zero ((h₀.mul_left 2).add (h₁.add h₂))

lemma outer_sum (hv : Calibrated v) (hJ : Moments v J₀)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : s < 1/4 ∨ 3/4 < s) :
    J₀ (4*s) + J₀ (4-4*s) ≤ J₀ 0 + J₀ 4 := by
  obtain ⟨ι,e,x,hl,h⟩ := series hv hJ
  have h₀ := h 0 le_rfl (by norm_num)
  have h₄ := h 4 (by norm_num) (by norm_num)
  have ha : 0 ≤ 4*s := by linarith [hs.1]
  have hb : 0 ≤ 4-4*s := by linarith [hs.2]
  have h₁ := h (4*s) ha (by rcases ht with ht|ht <;> linarith)
  have h₂ := h (4-4*s) hb (by rcases ht with ht|ht <;> linarith)
  have hp : 4*s < 1 ∨ 4-4*s < 1 := ht.imp (by intro; linarith) (by intro; linarith)
  exact hasSum_le (fun i => outside hv.a_pos (hl i) ha hb (by ring) hp (x i))
    (h₁.add h₂) (h₀.add h₄)

end Corner.ModeSign
