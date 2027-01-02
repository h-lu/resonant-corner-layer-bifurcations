module
public import Resonant.ScaledLine.Algebra

@[expose] public noncomputable section
namespace Corner.ScaledLine
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity

lemma Tracks.extend (hU : Tracks i K U f) (ha : 0 < a) (hK : Ioo (-a) a ⊆ K)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, h*s ∉ K → U h s = 0) : Tracks i univ U f := by
  obtain ⟨hc,P,hP,hf,hu⟩ := hU
  have hQ : Envelope i (fun s => a⁻¹ * |s| * P s) :=
    ((Envelope.const (inv_nonneg.mpr ha.le)).mul Envelope.coord).mul hP
  refine ⟨hc,_,hP.add hQ,fun s => (hf s).trans (le_add_of_nonneg_right (hQ.basic.pos _)),?_⟩
  filter_upwards [hu,he,self_mem_nhdsWithin] with h hu he hh s _
  change 0 < h at hh
  rw [mul_add]
  by_cases hs : h*s ∈ K
  · exact (hu s hs).trans (le_add_of_nonneg_right (mul_nonneg hh.le (hQ.basic.pos _)))
  rw [he s hs,zero_sub,abs_neg]
  have ht : a ≤ |h*s| := le_of_not_gt (fun h => hs (hK (abs_lt.mp h)))
  rw [abs_mul,abs_of_pos hh] at ht
  have he' : 1 ≤ h*(a⁻¹ * |s|) := by
    rw [mul_left_comm,le_inv_mul_iff₀ ha,mul_one]
    exact ht
  rw [← mul_assoc h]
  exact (hf s).trans ((le_mul_of_one_le_left (hP.basic.pos _) he').trans
    (le_add_of_nonneg_left (mul_nonneg hh.le (hP.basic.pos _))))

lemma Tracks.int (hU : Tracks true univ U f)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), AEStronglyMeasurable (U h) volume) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), |(∫ s, U h s) - ∫ s, f s| ≤ c*h := by
  obtain ⟨hc,P,hP,hf,hu⟩ := hU
  have hi := hP.int
  have hf' := hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun s => hf s)
  have hp : 0 ≤ ∫ s, P s := integral_nonneg hP.basic.pos
  refine ⟨(∫ s, P s)+1,by positivity,?_⟩
  filter_upwards [hu,hm,self_mem_nhdsWithin] with h hh hm h₀
  change 0 < h at h₀
  have hg := (hi.const_mul h).mono' (hm.sub hc.aestronglyMeasurable)
    (Eventually.of_forall fun s => hh s (mem_univ _))
  have hi' : Integrable (U h) := by simpa using hg.add hf'
  rw [← integral_sub hi' hf']
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono hg.abs (hi.const_mul h) (fun s => hh s (mem_univ _))).trans ?_)
  rw [integral_const_mul]
  linarith

lemma Tracks.to_const (hf : Continuous f) (hg : PolynomialGrowth f)
    (he : ∃ P, Major P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, h*s ∈ K → |U h s - f s| ≤ h * P s) :
    Tracks false K U f := by
  obtain ⟨P,hP,he⟩ := he
  refine ⟨hf,_,(Envelope.abs_poly hf hg).add ⟨hP,by simp⟩,
    fun s => le_add_of_nonneg_right (hP.pos s),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h hh hm s hs
  exact (hh s hs).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (abs_nonneg _)) (le_of_lt hm))

end Corner.ScaledLine
