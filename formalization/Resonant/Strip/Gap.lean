module
public import Resonant.Strip.Coercive

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}
variable {u₀ u₁ : Triple} {i₀ j₀ : Axis} {r : Row} {P Q : Matrix}
variable {y y₁ : H} {u₂ v₂ : graph S.A} {D D' : graph S.A →L[ℂ] H}
variable {φ ψ : Plane → ℂ} {s₁ : ℂ}


namespace Bound

variable (b : Bound S M h)

lemma eigen_lower {m : ℕ} (he : (b.problem m).Eigen a u₂) (hn : u₂ ≠ 0) :
    (h*m)^2 - b.shift ≤ a := by
  have hs := ((b.problem m).eigen_iff _ _).mp he u₂
  change ⟪u₂,operator S M h m u₂⟫_ℂ = _ at hs
  have hh := congrArg Complex.re hs
  rw [operator,plus_self,inner_self_eq_norm_sq_to_K] at hh
  change _ = ((a:ℂ)*(‖J S.A u₂‖:ℂ)^2).re at hh
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (Meridian.norm_pos (S := S) hn))
  linarith only [hh,b.coercive u₂,mul_nonneg b.pos.le (sq_nonneg ‖u₂‖)]

lemma mode_lower (hs : S.L.potential = v.lower) (hf : CMode v M h m a f) :
    (h*m)^2 - b.shift ≤ a := by
  have he : (b.problem m).Eigen a (Meridian.lift S hf.1) := (((b.data hs m).classical hf.1).mp hf).2
  apply b.eigen_lower he
  intro hz
  have ht : ‖J S.A (Meridian.lift S hf.1)‖ = Real.sqrt period := (read (mem hf.1)).normal_iff.mp hf.2.1
  rw [hz,map_zero,norm_zero] at ht
  exact (Real.sqrt_pos.mpr positive).ne ht

lemma spectrum (hs : S.L.potential = v.lower) (hr : ∀ m, Meridian.Regular (b.problem m)) :
    CylinderSpectrum v M h :=
  ⟨fun m => (b.data hs m).spectrum (hr m),b.shift,b.large,fun _ _ _ => b.mode_lower hs⟩

end Bound


end Corner.Strip
