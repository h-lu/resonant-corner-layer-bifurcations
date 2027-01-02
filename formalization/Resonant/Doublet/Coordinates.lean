module
public import Resonant.Doublet.Mix

@[expose] public noncomputable section
namespace Corner.Doublet
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}

open Duo
variable {b₁ b₂ : ℝ} {u₁ u₂ : graph S.A} {X : ℂ × ℂ}


structure Cluster (R : Resolution P) (M : Cylinder) (h a r K : ℝ) (i j : ℕ) : Prop where
  lower : Controls P M h
  pos : 0 < r
  short : r ≤ 1
  bound : 0 ≤ K
  shift : a + S.d ≤ K
  outer : ∀ k, |R.val k - a| < r → k = i ∨ k = j

def coordinates (R : Resolution P) (u w : graph S.A) (i j : ℕ) :
    (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ where
  toFun X := (Duo.coeff R (mix u w X) i,Duo.coeff R (mix u w X) j)
  map_add' X Y := by simp only [mix_add,Duo.coeff,map_add,inner_add_right,Prod.mk_add_mk]
  map_smul' α X := by
    simp only [mix_scale,Duo.coeff,map_smul,inner_smul_right,RingHom.id_apply]
    rfl

def Match (R : Resolution P) (i j : ℕ) (u y : graph S.A) :=
  Duo.coeff R u i = Duo.coeff R y i ∧ Duo.coeff R u j = Duo.coeff R y j

namespace Cluster

variable (H : Cluster R M h a r K i j)
include H

lemma outside (hi : Duo.coeff R u i = 0) (hj : Duo.coeff R u j = 0) :
    Outside R a r u u := by
  refine ⟨fun k hk => ?_,fun _ => Or.inl rfl⟩
  rcases H.outer k hk with rfl|rfl
  · exact hi
  exact hj

theorem match_two (hw : Independent u w b) (hu : Residual M h P.T a ε u)
    (hv : Residual M h P.T a ε w) (he : 16 * ε^2 * (1+K) < r^2 * b)
    (y : graph S.A) : ∃ X, Match R i j (mix u w X) y := by
  let T := coordinates R u w i j
  have hin : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro X hx
    by_contra hn
    have ho := H.outside (u := mix u w X) (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    have hm := ho.mass H.lower (mix_residual hu hv X) H.pos H.short H.bound H.shift
    linarith only [hm,mul_le_mul_of_nonneg_left (mix_lower hw X) (sq_nonneg r),
      mul_lt_mul_of_pos_right he (sq_pos_of_pos (norm_pos_iff.mpr hn))]
  obtain ⟨X,hX⟩ := (LinearMap.injective_iff_surjective.mp hin) (Duo.coeff R y i,Duo.coeff R y j)
  exact ⟨X,congrArg Prod.fst hX,congrArg Prod.snd hX⟩

end Cluster


end Corner.Doublet
