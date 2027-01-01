module
public import Resonant.ShapePotential.Tail

@[expose] public noncomputable section
namespace Corner.ShapePotential
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide ShapeSpeed

def logRest (B : Block v P) (σ : Bool) : ShapeOrder.Family :=
  fun q p => fderiv ℝ (tail B q) (0,0,p) (dir σ)

lemma tail_data (hk : K ⊆ B.K) :
    ∀ᶠ y in tests K, DifferentiableAt ℝ (tail B y.1) (0,0,y.2) ∧
      |rest B y.1 y.2| ≤ y.1.2^2 ∧ ‖fderiv ℝ (tail B y.1) (0,0,y.2)‖ ≤ y.1.2^2 := by
  filter_upwards [inside K,(time K).eventually (Ioc_mem_nhdsGT one_pos)] with y hy ht
  exact tail_bound B (hk hy.1) ht hy.2

lemma rated_rest (hk : K ⊆ B.K) : Rated K false 2 (rest B) := by
  have he : Size K 2 (rest B) := by
    refine ⟨0,1,one_pos,?_⟩
    filter_upwards [tail_data hk] with y hy
    simpa only [one_mul,GroundForm.height,pow_zero,mul_one] using hy.2.1
  apply Rated.build (ShapeOrder.Along.bare he)
  intro σ
  have hs : Size K 2 (logRest B σ) := by
    refine ⟨0,‖dir σ‖+1,by positivity,?_⟩
    filter_upwards [tail_data hk] with y hy
    rw [GroundForm.height,pow_zero,mul_one,mul_comm,← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hy.2.2 (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (sq_nonneg _))
  refine ⟨_,ShapeOrder.Along.bare hs,?_⟩
  filter_upwards [tail_data hk] with y hy
  have hd := hy.1
  rw [← route_zero σ] at hd
  simp_rw [rest_eq B σ]
  rw [logRest,← route_zero σ]
  exact hd.hasFDerivAt.comp_hasDerivAt 0 (route_deriv σ y.2)

lemma finite_three (B : Block v P) (K : Set ℝ) :
    Agree K (rest B + (step^2 * term B 2 + step^3 * term B 3))
      (total B - step * term B 1) := by
  have ht := (ShapeTail.cut_one B.choice.toChosen 3).eventually_nhds
  filter_upwards [(time K).eventually (ht.filter_mono nhdsWithin_le_nhds)] with y hy
  filter_upwards [continuousAt_snd.eventually hy] with q hq
  have he (j : ℕ) (hj : j < 3) : B.θ (q.2/B.α j) = 1 := hq j (Finset.mem_range.mpr hj)
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,rest,step,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,ShapeCut.sumTerm,scaledTerm,he 0 (by decide),he 1 (by decide),
    he 2 (by decide),one_mul,pow_one]
  change total B q y.2 - (q.2 * term B 1 q y.2 + q.2^2*term B 2 q y.2 +
      q.2^3*term B 3 q y.2) + _ = _
  ring

theorem beyond (hk : K ⊆ B.K) (D₀ : ShapeSlide.Domain P.I K) :
    Rated K false 2 (total B - step * term B 1) := by
  have h₂ := ((rated_step K false).power 2).mul (rated_term B D₀ 2)
  have h₃ := ((rated_step K false).power 3).mul (rated_term B D₀ 3)
  exact ((rated_rest hk).add (h₂.add (h₃.lower (by decide)))).congr (finite_three B K)

end Corner.ShapePotential
