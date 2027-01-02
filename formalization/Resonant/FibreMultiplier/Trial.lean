module
public import Resonant.FibreMultiplier.Quartic
public import Resonant.Trial.Energy
public import Resonant.Trial.Homogeneous
public import Resonant.Trial.Reduction

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.Trial.Energy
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

theorem axial_estimate (S : Stable v M h R) (I : Quartic.Isolated v M L h c n 0 ξ)
    (ha : ∀ σ, |L h n 0 σ| ≤ c) (hc : c ≤ 1) (hq : AxialOneQuartic v M h ξ s a)
    (hw : Residual v M h η (axial_forcing M h ξ s) w)
    (hb : waveNorm w ≤ B) (hg : waveNorm (axial_forcing M h ξ s) ≤ B)
    (hd : ‖(b:ℂ) + bracket (axial_forcing M h ξ s) w‖ ≤ δ) :
    |a-b| ≤ error R B c η + δ := by
  obtain ⟨u,hu,hz⟩ := axial_one_iff.mp hq
  have hf := axial_force_rapid I.valid I.frame.1 s
  have ht := comparison S I ha hc hf hu hw hb hg
  rw [← bracket_conj hf hu.1.1,hz,map_neg,Complex.conj_ofReal,neg_sub_left,norm_neg,add_comm _ (a:ℂ)] at ht
  have hr := norm_sub_le ((a:ℂ) + bracket (axial_forcing M h ξ s) w)
    ((b:ℂ) + bracket (axial_forcing M h ξ s) w)
  rw [add_sub_add_right_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hr
  exact hr.trans (add_le_add ht hd)
end Corner.Trial

-- Fibre-weighted version of Resonant.Trial.Homogeneous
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

lemma axial_force_scale (M : Cylinder) (h : ℝ) (ξ : Wave) (s : ℂ) (r : ℝ) :
    axial_forcing M h ξ (r*s) = (r:ℂ)^2 • axial_forcing M h ξ s := by
  funext z x
  simp only [axial_forcing,axial_sourceW,realWave,Pi.smul_apply,smul_eq_mul,star_mul,Complex.star_def,
    Complex.conj_ofReal]
  ring

lemma axial_scale_one (I : Quartic.Isolated v M L h c n 0 ξ)
    (hq : AxialOneQuartic v M h ξ s a) (r : ℝ) :
    AxialOneQuartic v M h ξ (r*s) (a*r^4) := by
  obtain ⟨T,hs⟩ := scale I.calibrated.lower
  let D := (I.valid.bound T).data hs 0
  obtain ⟨u,hu,he⟩ := axial_one_iff.mp hq
  have hf := axial_force_rapid I.valid I.frame.1 s
  have hh := travel I.frame
  rw [axial_one_iff,axial_force_scale]
  refine ⟨(r:ℂ)^2 • u,⟨⟨smul_rapid hu.1.1 _,?_,?_⟩,?_⟩,?_⟩
  · rw [bracket_mul hh.fst hu.1.1,hu.1.2.1,mul_zero]
  · rw [bracket_mul hh.snd hu.1.1,hu.1.2.2,mul_zero]
  · intro w hw
    rw [form_mul D hw.1 hu.1.1,hu.2 w hw,bracket_mul hw.1 hf]
  rw [bracket_mul (smul_rapid hf _) hu.1.1,
    ← bracket_conj hu.1.1 (smul_rapid hf _),bracket_mul hu.1.1 hf,map_mul,map_pow,
    Complex.conj_ofReal,bracket_conj hu.1.1 hf,he,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma axial_full (I : Quartic.Isolated v M L h c n 0 ξ)
    (hq : ∀ s : ℂ, ‖s‖ = 1 → ∃ a, AxialOneQuartic v M h ξ s a ∧ |a-b| ≤ ε) (u : ℂ) :
    ∃ a, AxialOneQuartic v M h ξ u a ∧ |a-b*‖u‖^4| ≤ ε*‖u‖^4 := by
  obtain ⟨s,hs,he⟩ := unit u
  obtain ⟨a,ha,hb⟩ := hq s hs
  have ht := axial_scale_one I ha ‖u‖
  rw [he] at ht
  refine ⟨_,ht,?_⟩
  rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ ‖u‖^4 by positivity)]
  exact mul_le_mul_of_nonneg_right hb (by positivity)
end Corner.Trial

-- Fibre-weighted version of Resonant.Trial.Reduction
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

structure AxialTests (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling)
    (R B C b : ℝ) : Prop where
  stable : ∀ᶠ h in 𝓝[>] (0:ℝ), Stable v M h R
  trial : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, 0 < n → (∀ σ, |L h n 0 σ| ≤ margin v M*h) →
    ∀ s : ℂ, ‖s‖ = 1 →
    let f := axial_forcing M h (ψ h n 0) s
    ∃ w, Residual v M h (C*rate h) f w ∧ waveNorm w ≤ B ∧ waveNorm f ≤ B ∧
      ‖(b:ℂ) + bracket f w‖ ≤ C*rate h

theorem AxialTests.onePair (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hb : AxialBstar v M b) (ht : AxialTests v M L ψ R B C b) : AxialOnePair v M L ψ := by
  refine ⟨b,hb,fun ε hε => ⟨margin v M,margin_pos hv.a_pos hm,?_⟩⟩
  have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc := hz.const_mul (margin v M)
  rw [mul_zero] at hc
  filter_upwards [ht.stable,ht.trial,isolate hv hm hw,hc.eventually (ge_mem_nhds zero_lt_one),
    (small_error R B (margin v M) C).eventually (ge_mem_nhds hε)]
    with h hs hp hi hc he n hn ha
  have I := hi n hn ha
  apply axial_full I
  intro s hu
  obtain ⟨w,hw,hw',hf,hd⟩ := hp _ hn ha s hu
  obtain ⟨a,hq,_⟩ := I.axial_one s
  exact ⟨a,hq,(axial_estimate hs I ha hc hq hw hw' hf hd).trans he⟩
end Corner.Trial
