module
public import Resonant.Meridian.Equations

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}
variable {P : Problem S}


lemma Rep.normal_iff (hf : Rep y f) : bracket f f = 1 ↔ ‖y‖ = Real.sqrt period := by
  rw [hf.bracket_eq hf,div_eq_iff period_ne,one_mul,inner_self_eq_norm_sq_to_K]
  change (‖y‖:ℂ)^2 = (period:ℂ) ↔ _
  rw [← Complex.ofReal_pow,Complex.ofReal_inj,← Real.sqrt_inj (sq_nonneg _) positive.le,
    Real.sqrt_sq (norm_nonneg _)]

lemma norm_pos {u : graph S.A} (hu : u ≠ 0) : 0 < ‖J S.A u‖ :=
  norm_pos_iff.mpr fun he => hu (J_injective S.L S.A (he.trans (map_zero _).symm))

def normalize (S : Scale) (u : graph S.A) :=
  ((Real.sqrt period / ‖J S.A u‖ : ℝ):ℂ) • u

lemma normalize_norm {u : graph S.A} (hu : u ≠ 0) : ‖J S.A (normalize S u)‖ = Real.sqrt period := by
  have hp := norm_pos (S := S) hu
  rw [normalize,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']

namespace Realization

variable (D : Realization v M h m) {r : graph D.scale.A}

lemma smooth_eigen (hreg : Regular D.prob) (he : D.prob.Eigen a r)
    (hn : ‖J D.scale.A r‖ = Real.sqrt period) :
    ∃ f, CMode v M h m a f ∧ Represents r (waveJet f) := by
  obtain ⟨f,hf,hr⟩ := hreg.eigen he
  have h := lift_ext (S := D.scale) hf hr
  refine ⟨f,(D.classical hf).mpr ⟨hr.normal_iff.mpr hn,?_⟩,?_⟩
  · rwa [← h]
  · rw [h]
    exact lifted D.scale hf

lemma of_nonzero (hreg : Regular D.prob) (he : D.prob.Eigen a r) (hr : r ≠ 0) :
    ∃ f, CMode v M h m a f ∧ Represents (normalize D.scale r) (waveJet f) :=
  D.smooth_eigen hreg (he.scale _) (normalize_norm hr)

lemma no_null (hreg : Regular D.prob) (hzero : ¬ ∃ w, CMode v M h m 0 w)
    (u : graph D.scale.A) (hu : D.prob.Eigen 0 u) : u = 0 := by
  by_contra hn
  obtain ⟨f,hf,_⟩ := D.of_nonzero hreg hu hn
  exact hzero ⟨_,hf⟩

end Realization


end Corner.Meridian
