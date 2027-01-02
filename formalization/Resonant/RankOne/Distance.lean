module
public import Resonant.RankOne.Accurate

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

variable {Y e : ℝ}

lemma inverse_state (hd : 0 < δ)
    (hv : ScalarModel.Valid (params B U i H₀ δ t,inverseY B U i H₀ δ t Y / δ^5)) :
    profile B U i (timeH H₀ t) (δ^4) (inverseY B U i H₀ δ t Y) =
      ScalarModel.state δ (vector B U i (timeH H₀ t))
        (params B U i H₀ δ t,Y/spanY B U i H₀ δ t) := by
  obtain ⟨he,hw⟩ := profile_at (i := i) (B := B) (U := U) (H₀ := H₀) (t := t)
    (x := inverseY B U i H₀ δ t Y) hd hv
  rw [he,inverseY,Morse.back,mul_div_cancel_left₀ _ (pow_ne_zero _ hd.ne')]
  rw [inverseY,Morse.back,mul_div_cancel_left₀ _ (pow_ne_zero _ hd.ne')] at hw
  exact ScalarModel.state_eq δ (vector B U i (timeH H₀ t))
    (params B U i H₀ δ t,Y/spanY B U i H₀ δ t) rfl rfl hw

lemma lift_distance (hh : 0 < h) (hu : Realizes B f u) (hv : Realizes B g v) :
    norm₂ B.d (lift U h f - lift U h g) = h * ‖emb B (u-v)‖ := by
  have hr : Realizes B (lift U h f - lift U h g) (h • (u-v)) := by
    rw [lift,lift,add_sub_add_left_eq_sub,← smul_sub]
    exact (hu.sub hv).smul _
  rw [norm₂,← pair_rep hr hr,pair_self,Real.sqrt_sq (norm_nonneg _),map_smul,norm_smul,
    Real.norm_of_nonneg hh.le]

lemma physical_distance {h y M e : ℝ} {q : ℝ}
    (hh : 0 < h) (he : |q - 2*y/M| ≤ (e/2)*(2*y/M)) :
    |h*q - 2*(h*y/M)| ≤ e*(h*y/M) := by
  rw [show h*q - 2*(h*y/M) = h*(q-2*y/M) by ring,abs_mul,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left he hh.le).trans_eq (by ring)

namespace SpectralStrip
variable (hs : SpectralStrip B U H₀ i L A₀ c K T p₀ b F W)
include hs

lemma mass_eq (ht : |t| ≤ H₀^p₀) :
    (scalarChart B U i H₀ (H₀^K) F W).M₃ B.d t = mass B U i H₀ t :=
  (pair_cube (hs.rect.spectrum.band.rep _ ht)).symm

lemma field_at (ht : |t| ≤ H₀^p₀) (hy : |Y| ≤ H₀^b) :
    Realizes B (field W H₀ t (inverseY B U i H₀ (H₀^K) t Y))
      (ScalarModel.state (H₀^K) (vector B U i (timeH H₀ t))
        (params B U i H₀ (H₀^K) t,Y/spanY B U i H₀ (H₀^K) t)) := by
  have h := (hs.domain ht).line Y hy
  have hx : |inverseY B U i H₀ (H₀^K) t Y| ≤ H₀^T := h.preimage.le
  rw [← inverse_state (B := B) (U := U) (i := i) (Y := Y) (H₀ := H₀) (t := t)
    (Real.rpow_pos_of_pos hs.rect.spectrum.band.pos K)
    (h.valid (hs.domain ht).horizontal)]
  exact (hs.graph ht hx).rep
end SpectralStrip

end Corner.RankOne
