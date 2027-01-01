module
public import Resonant.SmallBand.Amplitude

@[expose] public noncomputable section
namespace Corner.SmallBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}


open Rungs
variable {A E : ℝ} {w f g : graph S.A} {Q : Problem S} {R : Resolution Q} {N : ℕ}
variable {e y : Meridian.H} {U V : Wave} {d d₁ d₂ : ℝ → ℂ} {F G : Line}

lemma sum_norm {Y : Fin 3 → Meridian.H} (hy : Orthonormal ℂ Y) (d : Fin 3 → ℂ) :
    ‖∑ i, d i • Y i‖ ^ 2 = ∑ i, ‖d i‖^2 := by
  have he := hy.inner_sum d d Finset.univ
  apply Complex.ofReal_injective
  have hn := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, d i • Y i)
  rw [he] at hn
  rw [Complex.ofReal_pow,← show (∑ i, (starRingEnd ℂ) (d i) * d i) = (‖∑ i, d i • Y i‖:ℂ)^2 from hn,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (RCLike.inner_apply' (d i) (d i)).symm.trans
    ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (d i)).trans (Complex.ofReal_pow _ _).symm)

lemma two_zeros (v : Fin 3 → ℝ → ℂ) (x z : ℝ) :
    ∃ c : Fin 3 → ℂ, (∑ i, ‖c i‖^2) = 1 ∧ (∑ i, c i * v i x) = 0 ∧
      (∑ i, c i * v i z) = 0 := by
  let F : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi fun j =>
    ∑ i, v i (![x,z] j) • LinearMap.proj i
  obtain ⟨d,hd,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) (by simp))
  have hp : 0 < ∑ i, ‖d i‖^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩
  let r := Real.sqrt (∑ i, ‖d i‖^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  let c := (r:ℂ)⁻¹ • d
  have hc (j : Fin 2) : (∑ i, c i * v i (![x,z] j)) = 0 := by
    have he : F c = 0 := by rw [show c = (r:ℂ)⁻¹ • d from rfl,map_smul,LinearMap.mem_ker.mp hd,smul_zero]
    simpa only [F,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      smul_eq_mul,mul_comm,Pi.zero_apply] using congrFun he j
  refine ⟨c,?_,hc 0,hc 1⟩
  simp only [c,Pi.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,mul_pow,inv_pow,← Finset.mul_sum]
  rw [show r^2 = _ from Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

lemma residual_norm {Y : Fin 3 → Meridian.H} (hy : Orthonormal ℂ Y)
    {c : Fin 3 → ℂ} {ev : Fin 3 → ℝ} (hc : ∑ i, ‖c i‖^2 = 1)
    (he : ∀ i, |ev i| ≤ h^3) :
    ‖∑ i, (c i * (ev i:ℂ)) • Y i‖ ≤ h^3 := by
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans (he 0))
  rw [sum_norm hy]
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (he i) 2) (sq_nonneg ‖c i‖)
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,← Finset.sum_mul,hc,one_mul] using hi

end Corner.SmallBand
