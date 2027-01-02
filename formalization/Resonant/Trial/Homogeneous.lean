module
public import Resonant.Trial.Rate

@[expose] public noncomputable section
namespace Corner.Trial
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}


lemma force_scale (M : Cylinder) (h : ℝ) (ξ : Wave) (s : ℂ) (r : ℝ) :
    forcing M h ξ (r*s) = (r:ℂ)^2 • forcing M h ξ s := by
  funext z x
  simp only [forcing,sourceW,realWave,Pi.smul_apply,smul_eq_mul,star_mul,Complex.star_def,
    Complex.conj_ofReal]
  ring

lemma scale_one (I : Quartic.Isolated v M L h c n 0 ξ)
    (hq : OneQuartic v M h ξ s a) (r : ℝ) :
    OneQuartic v M h ξ (r*s) (a*r^4) := by
  obtain ⟨T,hs⟩ := scale I.calibrated.lower
  let D := (I.valid.bound T).data hs 0
  obtain ⟨u,hu,he⟩ := one_iff.mp hq
  have hf := force_rapid I.valid I.frame.1 s
  have hh := travel I.frame
  rw [one_iff,force_scale]
  refine ⟨(r:ℂ)^2 • u,⟨⟨smul_rapid hu.1.1 _,?_,?_⟩,?_⟩,?_⟩
  · rw [bracket_mul hh.fst hu.1.1,hu.1.2.1,mul_zero]
  · rw [bracket_mul hh.snd hu.1.1,hu.1.2.2,mul_zero]
  · intro w hw
    rw [form_mul D hw.1 hu.1.1,hu.2 w hw,bracket_mul hw.1 hf]
  rw [bracket_mul (smul_rapid hf _) hu.1.1,
    ← bracket_conj hu.1.1 (smul_rapid hf _),bracket_mul hu.1.1 hf,map_mul,map_pow,
    Complex.conj_ofReal,bracket_conj hu.1.1 hf,he,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma unit (s : ℂ) : ∃ t : ℂ, ‖t‖ = 1 ∧ (‖s‖:ℂ)*t = s := by
  by_cases hs : s = 0
  · exact ⟨1,norm_one,by simp [hs]⟩
  refine ⟨(‖s‖:ℂ)⁻¹*s,?_,mul_inv_cancel_left₀ (by exact_mod_cast norm_ne_zero_iff.mpr hs) s⟩
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)]

lemma full (I : Quartic.Isolated v M L h c n 0 ξ)
    (hq : ∀ s : ℂ, ‖s‖ = 1 → ∃ a, OneQuartic v M h ξ s a ∧ |a-b| ≤ ε) (u : ℂ) :
    ∃ a, OneQuartic v M h ξ u a ∧ |a-b*‖u‖^4| ≤ ε*‖u‖^4 := by
  obtain ⟨s,hs,he⟩ := unit u
  obtain ⟨a,ha,hb⟩ := hq s hs
  have ht := scale_one I ha ‖u‖
  rw [he] at ht
  refine ⟨_,ht,?_⟩
  rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ ‖u‖^4 by positivity)]
  exact mul_le_mul_of_nonneg_right hb (by positivity)


end Corner.Trial
