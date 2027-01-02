module
public import Resonant.SurfaceLift.Read

@[expose] public noncomputable section
namespace Corner.SurfaceLift
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy Rep)
open Compression (lift lift_at lift_out inside lift_near)
variable {B : Sheet N} {A L M : ℝ} {ξ ζ : B.space} {v₁ v₂ : Space B.hd}

variable {T₀ : Collar B.d}

structure Chain (B : Sheet N) (T : Collar B.d) (χ : Line) (ξ : B.space) (v : Space B.hd) where
  state : ℕ → B.space
  rep : ℕ → Field N
  lifted : ℕ → Space B.hd
  read : ∀ i, Couple B T χ (state i) (lifted i) (rep i)
  origin : Tendsto state atTop (𝓝 ξ)
  target : Tendsto lifted atTop (𝓝 v)

lemma build (hc : Cut χ B.d.r₀) (T₀ : Collar B.d) (ξ : B.space) :
    ∃ v, Nonempty (Chain B T₀ χ ξ v) := by
  obtain ⟨M,hb⟩ := bounds B.hd T₀ hc
  have hp := price_pos B.hd hb.pos
  obtain ⟨u,hu,he⟩ := B.approx ξ
  choose f hf using hu
  choose z hz using fun i => couple hc (hf i) T₀
  have hv : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp he.cauchySeq
      (Real.sqrt (ε^2/price B.d M)) (by positivity)
    refine ⟨n,fun i hi j hj => ?_⟩
    have ht := ((Real.lt_sqrt (dist_nonneg (x := u i) (y := u j))).mp (hn i hi j hj))
    rw [lt_div_iff₀ hp,dist_eq_norm,mul_comm] at ht
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((((hz i).sub hc (hz j)).upper hc hb).trans_lt ht)
  obtain ⟨v,ht⟩ := cauchySeq_tendsto_of_complete hv
  exact ⟨v,⟨u,f,z,hz,he,ht⟩⟩

lemma Chain.upper (hc : Cut χ B.d.r₀) (hb : Bounds T₀ χ M) (h₁ : Chain B T₀ χ ξ v₁) :
    ‖v₁‖^2 ≤ price B.d M * ‖ξ‖^2 :=
  le_of_tendsto_of_tendsto (h₁.target.norm.pow 2)
    ((h₁.origin.norm.pow 2).const_mul _) (Eventually.of_forall fun i => (h₁.read i).upper hc hb)

lemma Chain.lower (hc : Cut χ B.d.r₀) (ha : ∀ y ∈ B.d.surface, a ≤ size B.d χ y)
    (h₁ : Chain B T₀ χ ξ v₁) (h₂ : Chain B T₀ χ ζ v₂) :
    a * dist (B.J ξ) (B.J ζ)^2 ≤ dist (J B.hd v₁) (J B.hd v₂)^2 := by
  refine le_of_tendsto_of_tendsto
    (((((B.J.continuous.tendsto ξ).comp h₁.origin).dist
      ((B.J.continuous.tendsto ζ).comp h₂.origin)).pow 2).const_mul _)
    ((((J B.hd).continuous.tendsto v₁|>.comp h₁.target).dist
      (((J B.hd).continuous.tendsto v₂).comp h₂.target)).pow 2) ?_
  filter_upwards with i
  have ht := ((h₁.read i).sub hc (h₂.read i)).lower hc ha
  simpa only [dist_eq_norm,Function.comp_apply,map_sub] using ht

end Corner.SurfaceLift
