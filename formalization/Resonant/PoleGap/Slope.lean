module
public import Resonant.PoleGap.Count

@[expose] public noncomputable section
namespace Corner.PoleGap
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}

def threshold (a A C : ℝ) := (1 + 2*C/a + 2*C/a)*A / (2*a)

lemma lip (hf : LocallyLipschitzOn K f) (c : ℝ) :
    LocallyLipschitzOn K (fun x => c * f x) := by
  intro x hx
  obtain ⟨D,t,ht,hd⟩ := hf hx
  have he := (ContinuousLinearMap.lsmul ℝ ℝ c : ℝ →L[ℝ] ℝ).lipschitzWith
  exact ⟨_,t,ht,he.comp_lipschitzOnWith hd⟩

lemma slope (ha : 0 < a) (hA : 0 < A) (hC : 0 < C) (hx : a ≤ x)
    (hc : c ∈ Icc (0:ℝ) 1) (hn : threshold a A C ≤ c*(y-z))
    (hu : |s-2*x*y/A| ≤ 2*C/x) (hv : |t-2*x*z/A| ≤ 2*C/x) :
    1 ≤ c*(s-t) := by
  have h₀ := div_le_div_of_nonneg_left (show 0 ≤ 2*C by positivity) ha hx
  have h₁ : 2*C/x ≤ 2*C/a := h₀
  have hp : 0 < threshold a A C := by unfold threshold; positivity
  have he : 1 + 2*C/a + 2*C/a ≤ c*(2*x*y/A-2*x*z/A) := by
    have hh := hp.le.trans hn
    rw [threshold,div_le_iff₀ (by positivity)] at hn
    rw [← sub_div,← mul_div_assoc,le_div_iff₀ hA]
    linarith only [hn,mul_le_mul_of_nonneg_right hx hh]
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hc.1
  have hk := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 hc.1
  have hl := mul_le_of_le_one_left (show 0 ≤ 2*C/x by have := ha.trans_le hx; positivity) hc.2
  linarith only [hh,hk,hl,h₁,he]

lemma expands (R : Roots v (Icc a b) U H j C) (ha : 0 < a) (hA : 0 < v.a)
    (hn : j ≤ n+m) (hi : j ≤ i+l) (hc : c ∈ Icc (0:ℝ) 1)
    (he : threshold a v.a C ≤ c*((n:ℝ)^2-(i:ℝ)^2)) (τ σ : Bool) :
    Expanding (Icc a b) (fun x => c*(inverse (H n m τ) x - inverse (H i l σ) x)) := by
  refine InverseSquare.expanding (lip ((R.lip _ _ hn τ).sub (R.lip _ _ hi σ)) c) ?_
  filter_upwards [R.speed _ _ hn τ,R.speed _ _ hi σ,ae_restrict_mem measurableSet_Icc]
    with x hx hy hz
  erw [((hx.1.hasDerivAt.sub hy.1.hasDerivAt).const_mul c).deriv]
  exact slope ha hA R.pos hz.1 hc he hx.2 hy.2

lemma fast (R : Roots v (Icc a b) U H j C) (ha : 0 < a) (hA : 0 < v.a)
    (hn : j ≤ n+m) (hi : j ≤ i+l) (hc : c ∈ Icc (0:ℝ) 1)
    (he : threshold a v.a C ≤ c*|(n:ℝ)^2-(i:ℝ)^2|) (σ : Bool) :
    Fast (Icc a b) c (inverse (H n m false)) (inverse (H i l σ)) := by
  rcases le_total ((i:ℝ)^2) ((n:ℝ)^2) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
    exact .inl (expands R ha hA hn hi hc he false σ)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at he
  exact .inr (expands R ha hA hi hn hc he σ false)

end Corner.PoleGap
