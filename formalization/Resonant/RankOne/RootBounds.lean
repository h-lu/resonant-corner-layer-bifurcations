module
public import Resonant.RankOne.Distance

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

lemma ratio_identity {Y m m₀ d : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀) (hd : 0 < d) :
    d^5*(2*(Y/(m*d^5))) = 2*Y/m₀ * (m₀/m) := by field_simp

lemma level_error {a b e : ℝ} (h : a = Y*b) (he : |b-2| ≤ e) :
    |a - 2*Y| ≤ e*|Y| := by
  rw [h,mul_comm Y,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

namespace SpectralStrip
variable (hs : SpectralStrip B U H₀ i L A₀ c K T p₀ b F W)
include hs

lemma distance (ht : |t| ≤ H₀^p₀)
    (ha : Accuracy B U i H₀ (H₀^K) t e) (hy : Y^2 = -minimumG B U i H₀ (H₀^K) t)
    (hp : 0 ≤ Y) :
    let χ := scalarChart B U i H₀ (H₀^K) F W
    let z := timeH H₀ t * Y / χ.M₃ B.d 0
    |norm₂ B.d (χ.u t Y - χ.u t (-Y)) - 2*z| ≤ e*z := by
  have hb := hs.rect.spectrum.band
  have h₀ : |(0:ℝ)| ≤ H₀^p₀ := by rw [abs_zero]; exact Real.rpow_nonneg hb.pos.le _
  have hm₀ : 0 < mass B U i H₀ 0 := (hb.frame 0 h₀).oriented.2
  have hm : 0 < mass B U i H₀ t := (hb.frame _ ht).oriented.2
  have hi := (hs.root_inside ht hy).le
  have hu := hs.field_at ht hi
  have hv := hs.field_at ht (Y := -Y) (by rwa [abs_neg])
  have hh : 0 < timeH H₀ t := mul_pos hb.pos (Real.exp_pos _)
  have hd := Real.rpow_pos_of_pos hb.pos K
  have he := (ha.2 Y hy).distance (2*Y/mass B U i H₀ 0) (by positivity)
    (ratio_identity (Y := Y) hm hm₀ hd) (div_nonneg hp (hs.domain ht).vertical.le)
    (vector B U i (timeH H₀ t)) (pair_one (hb.frame _ ht).unit.norm)
  dsimp only
  rw [hs.mass_eq h₀]
  rw [neg_div] at hv
  have he' := lift_distance (U := U) hh hu hv
  rw [show (scalarChart B U i H₀ (H₀^K) F W).u t Y -
      (scalarChart B U i H₀ (H₀^K) F W).u t (-Y) =
      lift U (timeH H₀ t) (field W H₀ t (inverseY B U i H₀ (H₀^K) t Y)) -
      lift U (timeH H₀ t) (field W H₀ t (inverseY B U i H₀ (H₀^K) t (-Y))) from rfl,he']
  exact physical_distance hh he

lemma estimates (ht : |t| ≤ H₀^p₀) (ha : Accuracy B U i H₀ (H₀^K) t e) :
    RootEstimates B.d H₀ t L e (scalarChart B U i H₀ (H₀^K) F W) := by
  refine ⟨fun Y hy => ?_,fun hm => ?_⟩
  · have hi := (hs.root_inside ht hy).le
    have hd := hs.domain ht
    have hl := hd.line _ hi
    exact ⟨(hs.eigen ht hi).1,level_error (hl.relative hd.vertical) (ha.2 Y hy).spectral,
      hl.sign hd.vertical⟩
  exact ⟨hs.distance ht ha (Real.sq_sqrt (neg_nonneg.mpr hm.le)) (Real.sqrt_nonneg _),
    hs.separated ht hm⟩

lemma signed (ht : |t| ≤ H₀^p₀) (hy : Y^2 = -minimumG B U i H₀ (H₀^K) t) :
    SignedInertia B.d (timeH H₀ t) ((scalarChart B U i H₀ (H₀^K) F W).u t Y) i Y :=
  (hs.eigen ht (hs.root_inside ht hy).le).2
end SpectralStrip

end Corner.RankOne
