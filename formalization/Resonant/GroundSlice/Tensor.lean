module
public import Resonant.GroundSlice.Closure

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

def pureWave (S : Scale) (d : ℝ → ℂ) := tensor (S.L.φ 0) d

lemma rapid (S : Scale) (hd : Circular d) : rapidWave (pureWave S d) :=
  tensor_rapid (S.L.smooth _) (S.L.tail _) hd.smooth hd.per

def pureVec (S : Scale) (hd : Circular d) := Meridian.lift S (rapid S hd)

lemma represents (S : Scale) (hd : Circular d) :
    Rep (J S.A (pureVec S hd)) (pureWave S d) := (lifted S _).val

lemma bottom (hr : Rep (J S.A f) (pureWave S d)) : Bottom f := by
  apply bottom_of_orthogonal
  intro q hq
  rw [(vector_rep S.L q).scalar hr,basisFn,pureWave,Carrier.separated,S.L.orth _ _ hq]
  simp

lemma scalar (hr : Rep (J S.A f) (pureWave S d)) (hu : Rep (J S.A u) U) :
    ⟪J S.A f,J S.A u⟫_ℂ = ∫ x in (0:ℝ)..period, star (d x) * amplitude S U x := by
  have he (z x : ℝ) : star (pureWave S d z x) * U z x =
      star (d x) * (axial (S.L.φ 0) * U) z x := by
    simp only [pureWave,tensor,Pi.mul_apply,axial,Meridian.angular,star_mul,
      Complex.star_def,Complex.conj_ofReal]
    ring
  rw [hr.scalar hu,bracket,cylInt,mul_div_cancel₀ _ period_ne]
  simp only [he,integral_const_mul,amplitude,integrate]

lemma pure_pair (hr : Rep e₁ (pureWave S d₁)) (hu : Rep e₂ (pureWave S d₂)) :
    ⟪e₁,e₂⟫_ℂ = ∫ x in (0:ℝ)..period, star (d₁ x) * d₂ x := by
  rw [hr.scalar hu,pureWave,pureWave,Carrier.separated,S.L.normal,ite_eq_left rfl,
    Complex.ofReal_one,one_mul,Carrier.pair,Carrier.average,mul_div_cancel₀ _ period_ne]

lemma pure_sq (hr : Rep e (pureWave S d)) : ‖e‖^2 = ∫ x in (0:ℝ)..period, ‖d x‖^2 := by
  have he := pure_pair hr hr
  have hh (x : ℝ) : star (d x) * d x = ((‖d x‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow]
    exact (RCLike.inner_apply' (d x) (d x)).symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _)
  simp only [hh,inner_self_eq_norm_sq_to_K,intervalIntegral.integral_of_le positive.le,
    integral_complex_ofReal] at he
  rw [intervalIntegral.integral_of_le positive.le]
  exact Complex.ofReal_injective ((Complex.ofReal_pow ..).trans he)

lemma pure_x (hd : Circular d) (hr : Rep (J S.A f) (pureWave S d)) :
    Rep (X S.A f) (pureWave S (deriv d)) := by
  rw [J_injective S.L S.A (hr.eq (represents S hd))]
  have hx := (lifted S (rapid S hd)).x
  change Rep _ (dx (tensor _ _)) at hx
  rw [Carrier.tensor_x _ hd] at hx
  exact hx

lemma project (hr : Rep (J S.A u) U) (hf : Rep (J S.A f) (pureWave S (amplitude S U))) :
    Rest (u-f) := by
  intro i
  have he : Rep (J S.A (mode S (0,i))) (pureWave S (harm i)) := vector_rep S.L (0,i)
  rw [map_sub,inner_sub_right,← J_mode S,scalar he hr,pure_pair he hf,sub_self]

lemma split (hr : Rep (J S.A u) U) (hu : rapidWave U) :
    ∃ f w, u = f+w ∧ Rep (J S.A f) (pureWave S (amplitude S U)) ∧ Bottom f ∧
      Rest w ∧ ∃ V, rapidWave V ∧ Rep (J S.A w) V := by
  have hf := represents S (circular S hu)
  exact ⟨_,_,(add_sub_cancel ..).symm,hf,bottom hf,project hr hf,_,
    sub_rapid hu (rapid S (circular S hu)),by rw [map_sub]; exact hr.sub hf⟩

end Corner.GroundSlice
