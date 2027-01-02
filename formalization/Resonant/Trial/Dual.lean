module
public import Resonant.Trial.Data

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


lemma self_norm (hf : rapidWave f) : ‖bracket f f‖ = waveNorm f * waveNorm f := by
  have ha := read (Meridian.mem hf)
  rw [ha.bracket_eq ha,inner_self_eq_norm_sq_to_K,norm_div,norm_pow,
    RCLike.norm_ofReal,abs_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Meridian.positive,
    ha.normalized,div_mul_div_comm,Real.mul_self_sqrt Meridian.positive.le,sq]

lemma norm_conj (hf : rapidWave f) (hu : rapidWave u) :
    ‖bracket f u‖ = ‖bracket u f‖ := by
  rw [← bracket_conj hf hu,Complex.norm_conj]

lemma norm_swap (D : Realization v M h m) (hf : rapidWave f) (hu : rapidWave u) :
    ‖cylinderForm v M h m f u‖ = ‖cylinderForm v M h m u f‖ := by
  rw [← form_conj D hf hu,Complex.norm_conj]

lemma Stable.restricted (S : Stable v M h R) (I : Quartic.Isolated v M L h c n 0 ξ)
    (hf : rapidWave f) (hu : Restricted v M h 0 ξ f u) :
    size h u ≤ R * (waveNorm u + waveNorm f) := by
  obtain ⟨T,hs⟩ := scale I.calibrated.lower
  let b := I.valid.bound T
  let D := b.data hs 0
  have he := I.full D (Orbit.regular b 0) hf hu
  exact (S.bound ((travel I.frame).project hf).1 he).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((travel I.frame).contract hf)) S.positive.le)

lemma duality (S : Stable v M h R) (I : Quartic.Isolated v M L h c n 0 ξ)
    (hu : Restricted v M h 0 ξ f u) (hw : Residual v M h η f w) :
    waveNorm u ≤ η*(R*(1/c+1)) + waveNorm w := by
  obtain ⟨T,hs⟩ := scale I.calibrated.lower
  let b := I.valid.bound T
  let D := b.data hs 0
  have hr : Meridian.Regular D.prob := Orbit.regular b 0
  have hc := I.pos
  have hR := S.positive
  have ht := hw.pos
  rcases (wave_nonneg u).eq_or_lt with h|hp
  · rw [← h]
    exact add_nonneg (by positivity) (wave_nonneg _)
  obtain ⟨z,hz⟩ := (I.restricted hu.1.1).exists
  have hd := (S.restricted I hu.1.1 hz).trans (mul_le_mul_of_nonneg_left
    (add_le_add (show waveNorm z ≤ (1/c)*waveNorm u by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀' hc]
      exact I.bound_norm hu.1.1 hz) le_rfl) hR.le)
  have ht' : ‖bracket z f‖ = waveNorm u * waveNorm u := by
    rw [← hu.2 z hz.1,norm_swap D hz.1.1 hu.1.1,hz.2 u hu.1,self_norm hu.1.1]
  have hb : ‖cylinderForm v M h 0 z w‖ ≤ waveNorm w * waveNorm u := by
    rw [norm_swap D hz.1.1 hw.rapid,(I.full D hr hu.1.1 hz).2 w hw.rapid]
    have hg := travel I.frame
    exact (norm_bound hw.rapid (hg.project hu.1.1).1).trans
      (mul_le_mul_of_nonneg_left (hg.contract hu.1.1) (wave_nonneg _))
  have he := norm_sub_le (cylinderForm v M h 0 z w)
    (cylinderForm v M h 0 z w - bracket z f)
  rw [sub_sub_cancel,ht'] at he
  apply le_of_mul_le_mul_right _ hp
  exact (he.trans (add_le_add hb ((hw.error _ hz.1.1).trans
    (mul_le_mul_of_nonneg_left hd ht)))).trans_eq (by ring)


end Corner.Trial
