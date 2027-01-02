module
public import Resonant.Trial.Dual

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


lemma eigen_loss (S : Stable v M h R) (D : Realization v M h 0)
    (hw : Residual v M h η f w) (he : CMode v M h 0 a e) (ha : |a| ≤ c) (hc : c ≤ 1) :
    ‖bracket e f‖ ≤ c*waveNorm w + η*(R*2) := by
  have ht := norm_sub_le (cylinderForm v M h 0 e w)
    (cylinderForm v M h 0 e w - bracket e f)
  rw [sub_sub_cancel] at ht
  refine ht.trans (add_le_add ?_ ((hw.error _ he.1).trans
    (mul_le_mul_of_nonneg_left (S.eigen he (ha.trans hc)) hw.pos)))
  rw [eigen_left D he hw.rapid,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hv := norm_bound he.1 hw.rapid
  rw [normal he,one_mul] at hv
  exact mul_le_mul ha hv (norm_nonneg _) ((abs_nonneg _).trans ha)

lemma drop_bound (E : Duo e d) (hw : rapidWave w) (hf : rapidWave f)
    (he : ‖bracket e f‖ ≤ a) (hd : ‖bracket d f‖ ≤ a) :
    ‖bracket f (Quartic.project e d w) - bracket f w‖ ≤ 2*waveNorm w*a := by
  have h₁ : waveNorm e = 1 := by rw [waveNorm,E.left_norm,Complex.one_re,Real.sqrt_one]
  have h₂ : waveNorm d = 1 := by rw [waveNorm,E.right_norm,Complex.one_re,Real.sqrt_one]
  rw [Quartic.project,bracket_sub hf hw (add_rapid (smul_rapid E.fst _) (smul_rapid E.snd _)),
    sub_right_comm,sub_self,zero_sub,norm_neg,combine hf E.fst E.snd]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_conj hf E.fst,norm_conj hf E.snd]
  have ht := add_le_add
    (mul_le_mul (norm_bound E.fst hw) he (norm_nonneg _) (mul_nonneg (wave_nonneg _) (wave_nonneg _)))
    (mul_le_mul (norm_bound E.snd hw) hd (norm_nonneg _) (mul_nonneg (wave_nonneg _) (wave_nonneg _)))
  rw [h₁,h₂] at ht
  exact ht.trans_eq (by ring)

lemma projection_loss (S : Stable v M h R) (I : Quartic.Isolated v M L h c n 0 ξ)
    (ha : ∀ σ, |L h n 0 σ| ≤ c) (hc : c ≤ 1) (hf : rapidWave f)
    (hu : Restricted v M h 0 ξ f u) (hw : Residual v M h η f w) :
    ‖cylinderForm v M h 0 u w - bracket f w‖ ≤
      2 * waveNorm w * (c*waveNorm w + η*(R*2)) := by
  obtain ⟨T,hs⟩ := scale I.calibrated.lower
  let b := I.valid.bound T
  let D := b.data hs 0
  obtain ⟨e,d,E,he,hd⟩ := select (D.spectrum (Orbit.regular b 0)) I.index I.ord
  have G := travel I.frame
  have h₁ := covering I.frame he
  have h₂ := covering I.frame hd
  have ho : Perp e d u := ⟨hu.1.1,hu.1.span G h₁,hu.1.span G h₂⟩
  have hp := E.project hw.rapid
  rw [← form_conj D hw.rapid hu.1.1,← test_remove D E he hd ho hw.rapid,
    hu.2 _ (Quartic.change E G h₁ h₂ hp),bracket_conj hp.1 hf]
  exact drop_bound E hw.rapid hf (eigen_loss S D hw he (ha _) hc) (eigen_loss S D hw hd (ha _) hc)


end Corner.Trial
