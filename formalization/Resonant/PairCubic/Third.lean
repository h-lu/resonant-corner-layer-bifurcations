module
public import Resonant.PairCubic.Lower

@[expose] public noncomputable section
namespace Corner.PairCubic
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes
variable {D : PairAxes.Two} {z w₀ : E 4} {v₁ v₂ u₁ u₂ : E 2} {α β : ℂ}

lemma scales (hf : ContDiff ℝ ∞ F)
    (hs : ∀ t : ℝ, ∀ x, F (t • x) = t^3 • F x) (t : ℝ) (x : E k) (n : ℕ) :
    t^n • iteratedFDeriv ℝ n F (t • x) = t^3 • iteratedFDeriv ℝ n F x := by
  have he : (fun z => F (t • z)) = t^3 • F := funext (hs t)
  have hg : ContDiff ℝ n F := hf.of_le (by simp)
  exact (congrFun (iteratedFDeriv_comp_const_smul t hg) x).symm.trans
    (by rw [he,iteratedFDeriv_const_smul_apply hg.contDiffAt])

lemma constant (hf : ContDiff ℝ ∞ F)
    (hs : ∀ t : ℝ, ∀ x, F (t • x) = t^3 • F x) (x : E k) :
    iteratedFDeriv ℝ 3 F x = iteratedFDeriv ℝ 3 F 0 := by
  have ht := Azimuth.small.smul_const x
  rw [zero_smul] at ht
  have he : (fun t : ℝ => iteratedFDeriv ℝ 3 F (t • x)) =ᶠ[𝓝[>] 0]
      fun _ => iteratedFDeriv ℝ 3 F x := by
    filter_upwards [self_mem_nhdsWithin] with t h
    exact smul_right_injective _ (pow_ne_zero 3 (ne_of_gt h)) (scales hf hs t x 3)
  exact tendsto_nhds_unique tendsto_const_nhds
    (((hf.continuous_iteratedFDeriv (m := 3) (by simp)).tendsto 0).comp ht |>.congr' he)

lemma third (D : PairAxes.Two) (B C : ℝ) (z : E 4) :
    iteratedFDeriv ℝ 3 (field D B C) z = iteratedFDeriv ℝ 3 (field D B C) 0 :=
  constant (regular D B C) (homogeneous D B C) z

end Corner.PairCubic
