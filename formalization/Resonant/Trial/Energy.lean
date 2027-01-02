module
public import Resonant.Trial.Lost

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


def error (R B c η : ℝ) :=
  η*(R*(η*(R*(1/c+1)) + B + B)) + 2*B*(c*B + η*(R*2))

theorem comparison (S : Stable v M h R) (I : Quartic.Isolated v M L h c n 0 ξ)
    (ha : ∀ σ, |L h n 0 σ| ≤ c) (hc : c ≤ 1) (hf : rapidWave f)
    (hu : Restricted v M h 0 ξ f u) (hw : Residual v M h η f w)
    (hb : waveNorm w ≤ B) (hg : waveNorm f ≤ B) :
    ‖bracket u f - bracket f w‖ ≤ error R B c η := by
  have ht := (S.restricted I hf hu).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((duality S I hu hw).trans (add_le_add le_rfl hb)) hg) S.positive.le)
  have ht' := (hw.error u hu.1.1).trans (mul_le_mul_of_nonneg_left ht hw.pos)
  rw [norm_sub_rev] at ht'
  have he := projection_loss S I ha hc hf hu hw
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cylinderForm v M h 0 u w) _).trans
    (add_le_add ht' (he.trans ?_))
  have hw' := wave_nonneg w
  have hc' := I.pos
  have hR := S.positive
  have hη := hw.pos
  have hB := hw'.trans hb
  gcongr

theorem estimate (S : Stable v M h R) (I : Quartic.Isolated v M L h c n 0 ξ)
    (ha : ∀ σ, |L h n 0 σ| ≤ c) (hc : c ≤ 1) (hq : OneQuartic v M h ξ s a)
    (hw : Residual v M h η (forcing M h ξ s) w)
    (hb : waveNorm w ≤ B) (hg : waveNorm (forcing M h ξ s) ≤ B)
    (hd : ‖(b:ℂ) + bracket (forcing M h ξ s) w‖ ≤ δ) :
    |a-b| ≤ error R B c η + δ := by
  obtain ⟨u,hu,hz⟩ := one_iff.mp hq
  have hf := force_rapid I.valid I.frame.1 s
  have ht := comparison S I ha hc hf hu hw hb hg
  rw [← bracket_conj hf hu.1.1,hz,map_neg,Complex.conj_ofReal,neg_sub_left,norm_neg,add_comm _ (a:ℂ)] at ht
  have hr := norm_sub_le ((a:ℂ) + bracket (forcing M h ξ s) w)
    ((b:ℂ) + bracket (forcing M h ξ s) w)
  rw [add_sub_add_right_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hr
  exact hr.trans (add_le_add ht hd)


end Corner.Trial
