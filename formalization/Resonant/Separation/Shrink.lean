module
public import Resonant.Separation.Edges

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

variable {d : Data N} {r w : ℝ}

lemma increasing (hm : Minimum d U H t r χ) : StrictMonoOn (χ.Y t) (Icc (-r) r) :=
  rising (fun x hx => (hm.2.1 x hx).2.2.2.2.2.2.2.2.1)

lemma restrict_minimum (hm : Minimum d U H t r χ) (hW : w ≤ r)
    (hc : 0 < χ.M₃ d t) (he : Edges (χ.G t) w) : Minimum d U H t w χ := by
  have hY := increasing hm
  have hf : ∀ x, |x| ≤ r → χ.M₃ d t * χ.G t x = χ.m t + χ.Y t x ^ 2 :=
    fun x hx => (hm.2.1 x hx).2.2.2.2.2.2.2.2.2.1
  obtain ⟨hl,hu,x,hx,h₁,h₂⟩ := he
  have hw := (abs_nonneg _).trans_lt hx
  have hw' : |-w| ≤ r := by simpa [abs_of_pos hw] using hW
  have hw'' : |w| ≤ r := by rwa [abs_of_pos hw]
  have hxl := hY (abs_le.mp hw') (abs_le.mp (hx.le.trans hW)) (abs_lt.mp hx).1
  have hxu := hY (abs_le.mp (hx.le.trans hW)) (abs_le.mp hw'') (abs_lt.mp hx).2
  have hl' := mul_lt_mul_of_pos_left h₁ hc
  have hu' := mul_lt_mul_of_pos_left h₂ hc
  rw [hf x (hx.le.trans hW),hf (-w) hw'] at hl'
  rw [hf x (hx.le.trans hW),hf w hw''] at hu'
  have hn : χ.Y t (-w) < 0 := by
    by_contra! hn
    linarith only [hl',pow_le_pow_left₀ hn hxl.le 2]
  have hp : 0 < χ.Y t w := by
    by_contra! hp
    have hs := pow_le_pow_left₀ (neg_nonneg.mpr hp) (neg_le_neg hxu.le) 2
    rw [neg_sq,neg_sq] at hs
    linarith only [hu',hs]
  have hin (z : ℝ) (hz : |z| ≤ r) (h : χ.G t z < χ.G t (-w) ∧ χ.G t z < χ.G t w) :
      |z| < w := by
    have hlz := mul_lt_mul_of_pos_left h.1 hc
    have huz := mul_lt_mul_of_pos_left h.2 hc
    rw [hf z hz,hf (-w) hw'] at hlz
    rw [hf z hz,hf w hw''] at huz
    apply abs_lt.mpr
    constructor
    · by_contra! h
      have h₃ := hY.monotoneOn (abs_le.mp hz) (abs_le.mp hw') h
      have hs := pow_le_pow_left₀ (neg_nonneg.mpr hn.le) (neg_le_neg h₃) 2
      rw [neg_sq,neg_sq] at hs
      linarith only [hlz,hs]
    · by_contra! h
      have h₃ := hY.monotoneOn (abs_le.mp hw'') (abs_le.mp hz) h
      linarith only [huz,pow_le_pow_left₀ hp.le h₃ 2]
  obtain ⟨c,hc',hf',ht⟩ := hm.2.2.1
  have hcx : χ.G t c ≤ χ.G t x := by
    by_cases h : x = c
    · rw [h]
    exact (mul_le_mul_iff_right₀ hc).mp (hf'.trans_le (ht x (hx.le.trans hW) h).le)
  refine ⟨hm.1.subset (Icc_subset_Icc (neg_le_neg hW) hW) (convex_Icc ..),
    fun z hz => hm.2.1 z (hz.trans hW),
    ⟨c,hin c hc'.le ⟨hcx.trans_lt h₁,hcx.trans_lt h₂⟩,hf',fun z hz => ht z (hz.trans hW)⟩,?_⟩
  intro y hy
  obtain ⟨z,⟨hz,hg,hy'⟩,huniq⟩ := hm.2.2.2 y hy
  refine ⟨z,⟨(hin z hz (by rw [hg]; exact ⟨hl,hu⟩)).le,hg,hy'⟩,?_⟩
  exact fun u ha => huniq u ⟨ha.1.trans hW,ha.2⟩

lemma restore {X : ScalarChart N} {G : ℝ → ℂ → ℂ}
    (hm : ∀ t ∈ timeBox H P, Minimum d U H t (H^T) X.toRealChart)
    (hW : H^W ≤ H^T) (h : GraphSpectrum d U H L W P β X G) :
    GraphSpectrum d U H L T P β X G := by
  intro u hu
  obtain ⟨hd,hs,hr,he⟩ := h u hu
  refine ⟨hd,hs,hr,fun y hy => ?_⟩
  obtain ⟨he',x,⟨hx,hxy,hg⟩,_⟩ := he y hy
  refine ⟨he',x,⟨hx.trans hW,hxy,hg⟩,fun z hz => ?_⟩
  exact (increasing (hm u hu)).injOn (abs_le.mp hz.1) (abs_le.mp (hx.trans hW))
    (hz.2.1.trans hxy.symm)
end Corner.Separation
