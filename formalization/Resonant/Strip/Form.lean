module
public import Resonant.Strip.Integral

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


lemma weighted (S : Scale) (f g : Wave) (p : Plane) :
    (linear S p:ℂ) * sesq (f p.1 p.2) (g p.1 p.2) =
    sesq (times S.A f p.1 p.2) (times S.A g p.1 p.2) +
    ((1-S.d:ℝ):ℂ)*sesq (f p.1 p.2) (g p.1 p.2) := by
  have he : linear S p = S.A p.1 ^ 2 + (1-S.d) := by
    unfold linear
    linarith [S.shift.equation p.1]
  simp only [he,sesq,times,star_mul,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_add,Complex.ofReal_pow]
  ring

namespace Integrates

lemma central_int (M : Cylinder) (h : ℝ) (hu : Represents u₂ U) (hw : Represents v₂ W) :
    Integrates (fun p => polar (flat S M h p) (triple U p) (triple W p))
      ⟪u₂,central S M h v₂⟫_ℂ := by
  simp only [central,add_apply,smul_apply,inner_add_right,inner_scale_right,square_pair]
  apply ((((factor hu.z hw.z).add ((factor hu.x hw.x).mul _)).add
    (factor hu.weight hw.weight)).add ((factor hu.val hw.val).mul _)).congr
  intro p
  rw [polar_flat]
  change _ + (linear S p:ℂ) * sesq (U.val p.1 p.2) (W.val p.1 p.2) = _
  rw [weighted,← add_assoc]
  rfl

lemma blend_int (d : Valid M h) (hu : Represents u₂ U) (hw : Represents v₂ W) :
    Integrates (fun p => blended S M h p (triple U p) (triple W p))
      ⟪u₂,(central S M h + patch S M h) v₂⟫_ℂ := by
  rw [add_apply,inner_add_right]
  exact (central_int M h hu hw).add (patch_int d hu hw)

lemma original (d : Valid M h) (hs : S.L.potential = v.lower) (m : ℕ)
    (hu : Represents u₂ U) (hw : Represents v₂ W) :
    Integrates (Function.uncurry (raw v M h m U W)) ⟪u₂,operator S M h m v₂⟫_ℂ := by
  rw [operator,plus_pair]
  exact ((blend_int d hu hw).add ((factor hu.val hw.val).mul _)).congr (d.raw_eq hs m U W)

end Integrates

theorem Valid.form (d : Valid M h) (hs : S.L.potential = v.lower) (m : ℕ)
    (hu : Represents u₂ U) (hw : Represents v₂ W) :
    (period:ℂ)*jetForm v M h m U W = ⟪u₂,operator S M h m v₂⟫_ℂ := by
  have hi := Integrates.original d hs m hu hw
  rw [jetForm_raw,cyl_eq hi.integrable,mul_div_cancel₀ _ period_ne]
  exact hi.eq


end Corner.Strip
