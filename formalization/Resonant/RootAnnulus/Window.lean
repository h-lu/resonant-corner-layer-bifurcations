module
public import Resonant.RootAnnulus.Control

@[expose] public noncomputable section
namespace Corner.RootAnnulus
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open DilateField PhaseIndex
variable {W : E k → E k} {z : E k}
open NearZero
variable {R : ℝ}

structure Located (W : E k → E k) (R d δ t r : ℝ) (z : E k) : Prop where
  center : NearZero.Center W d t z
  mem : z ∈ EndCriteria.roots W r
  rest : ∀ x ∈ EndCriteria.roots W r \ {z}, t < 0 ∧ |‖x‖-R| < δ

lemma region (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {Φ : E k → ℝ} {W F : E k → E k} {r t : ℝ} {z : E k},
      d < r → DilateField.Data Φ W F (base (radial b) (DilateField.sign a t)) r ε →
      NearZero.Center W d t z → Located W (radius a b) d δ t r z := by
  let R := radius a b
  have hr : 0 < R := positive ha hb
  have h := (Azimuth.small.const_mul 2).mul_const (d⁻¹+1+R^2)
  rw [mul_zero,zero_mul] at h
  filter_upwards [Azimuth.small.eventually (Iic_mem_nhds (show 0 < 2*b by positivity)),
    h.eventually (gt_mem_nhds (show 0 < min a (4*b*R*δ) by positivity))]
    with ε he he' Φ W F r t z hj H hz
  refine ⟨hz,⟨by linarith [hz.1],hz.2.1⟩,fun x hx => ?_⟩
  have hx' : d ≤ ‖x‖ := le_of_not_ge fun hle => hx.2 (hz.2.2.1 x hle hx.1.2)
  have ht := far H.toComparison hd hx' hx.1.1 ((NearZero.eq_zero H x).mp hx.1.2)
  have hu := estimate H.nonneg he (sign_abs ha t) (square ha hb) ht
  exact identify hb hr (square ha hb) hδ (norm_nonneg _) (hu.trans_lt he')

theorem locate (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {Φ : E k → ℝ} {W F : E k → E k} {r t : ℝ},
      d < r → DilateField.Data Φ W F (base (radial b) (DilateField.sign a t)) r ε →
        ∃ z, Located W (radius a b) d δ t r z := by
  filter_upwards [center_plane (k := k) ha b,eventually_mem_nhdsWithin] with d h hd δ hδ
  filter_upwards [h,region (k := k) ha hb hd hδ] with ε he hu Φ W F r t hj H
  obtain ⟨z,hz⟩ := he hj H
  exact ⟨z,hu hj H hz⟩

end Corner.RootAnnulus
