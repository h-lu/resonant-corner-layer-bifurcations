module
public import Resonant.GroundSlice.Tensor

@[expose] public noncomputable section
namespace Corner.GroundSlice
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}

lemma Rest.reserve (hw : Rest w) (H : Ground v S γ) (M : Cylinder) (h : ℝ) :
    8 * margin S γ * Rungs.weight M h w ≤ energy (central S M h) w :=
  (hw.split H (Submodule.zero_mem _) M h).reserve H

lemma energy_cont (T : Op S) : Continuous (energy T) :=
  Complex.continuous_re.comp (continuous_id.inner T.continuous)

lemma cross_cont (T : Op S) (w : graph S.A) : Continuous (cross T w) :=
  Complex.continuous_re.comp (continuous_const.inner T.continuous)

lemma weight_cont (S : Scale) (M : Cylinder) (h : ℝ) : Continuous (Rungs.weight M h (S := S)) :=
  (energy_cont _).add (continuous_const.mul ((J S.A).continuous.norm.pow 2))

namespace Bottom
variable (hf : Bottom f)
include hf

lemma energy_eq (H : Ground v S γ) (M : Cylinder) (h : ℝ) :
    energy (central S M h) f = -v.a * Rayleigh.mass f + angularEnergy M h f := by
  refine hf.extend (P := fun f => energy (central S M h) f =
    -v.a * Rayleigh.mass f + angularEnergy M h f) ?_ fun _ hx => first_energy H hx M h
  unfold Rayleigh.mass angularEnergy
  exact isClosed_eq (energy_cont _) (by fun_prop)

lemma weight_eq (H : Ground v S γ) (M : Cylinder) (h : ℝ) :
    Rungs.weight M h f = (S.d-v.a) * ‖J S.A f‖^2 + angularEnergy M h f := by
  rw [Rungs.weight,hf.energy_eq H,Rayleigh.mass]; ring

lemma compressed (H : Compressed M h T C) :
    |energy T f| ≤ C*h^2 * Rungs.weight M h f := by
  refine hf.extend (P := fun f => |energy T f| ≤ C*h^2 * Rungs.weight M h f) ?_ H.compressed
  exact isClosed_le (energy_cont T).abs (continuous_const.mul (weight_cont S M h))

lemma mixed (H : Compressed M h T C) (w : graph S.A) :
    |cross T w f| ≤ C*h*Real.sqrt (Rungs.weight M h f)*Real.sqrt (Rungs.weight M h w) := by
  refine hf.extend (P := fun f => |cross T w f| ≤
    C*h*Real.sqrt (Rungs.weight M h f)*Real.sqrt (Rungs.weight M h w)) ?_ fun _ hx => H.mixed _ hx w
  exact isClosed_le (cross_cont T w).abs ((continuous_const.mul (weight_cont S M h).sqrt).mul continuous_const)

lemma young (H : Compressed M h T C) (he : 0 < η) (w : graph S.A) :
    2 * |cross T w f| ≤ C^2/η * h^2 * Rungs.weight M h f + η * Rungs.weight M h w := by
  refine hf.extend (P := fun f => 2 * |cross T w f| ≤
    C^2/η * h^2 * Rungs.weight M h f + η * Rungs.weight M h w) ?_ fun _ hx => H.young he hx w
  exact isClosed_le (continuous_const.mul (cross_cont T w).abs)
    ((continuous_const.mul (weight_cont S M h)).add continuous_const)

lemma central_zero (hw : Rest w) (H : Ground v S γ) (M : Cylinder) (h : ℝ) :
    cross (central S M h) w f = 0 := by
  refine hf.extend (P := fun f => cross (central S M h) w f = 0) ?_
    fun _ hx => (hw.split H hx M h).central_zero
  exact isClosed_eq (cross_cont _ w) continuous_const

lemma mass_zero (hw : Rest w) (H : Ground v S γ) (M : Cylinder) :
    (⟪J S.A w,J S.A f⟫_ℂ).re = 0 := by
  refine hf.extend (P := fun f => (⟪J S.A w,J S.A f⟫_ℂ).re = 0) ?_
    fun _ hx => (hw.split H hx M 0).mass_zero
  exact isClosed_eq (by fun_prop) continuous_const

lemma mass_add (hw : Rest w) (H : Ground v S γ) (M : Cylinder) :
    Rayleigh.mass (f+w) = Rayleigh.mass f + Rayleigh.mass w := by
  rw [add_comm,Rayleigh.mass,map_add,norm_add_sq (𝕜 := ℂ),show RCLike.re ⟪J S.A w,J S.A f⟫_ℂ = 0 from hf.mass_zero hw H M]
  unfold Rayleigh.mass
  ring

lemma weight_add (hw : Rest w) (H : Ground v S γ) (M : Cylinder) (h : ℝ) :
    Rungs.weight M h (f+w) = Rungs.weight M h f + Rungs.weight M h w := by
  rw [Rungs.weight,expand (symmetric_central _ _ _),hf.central_zero hw H,hf.mass_add hw H M,
    Rungs.weight,Rungs.weight]
  ring

end Bottom

end Corner.GroundSlice
