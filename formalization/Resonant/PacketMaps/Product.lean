module
public import Resonant.PacketMaps.Space

@[expose] public noncomputable section
namespace Corner.PacketMaps
open Set Filter Topology MeasureTheory Meridian Packets PacketFrame
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

def mix (M : Fin r → Cylinder) (h : ℝ) (u w : Packet r) : Packet r :=
  fun i m z x => (multiplier (M i) h z x : ℂ) * ∑' j : ℤ, u i j z x * w i (m-j) z x

lemma mix_comm (M : Fin r → Cylinder) (h : ℝ) (u w : Packet r) :
    mix M h u w = mix M h w u := by
  funext i m z x
  unfold mix
  congr 1
  rw [← (Equiv.subLeft m).tsum_eq]
  apply tsum_congr
  intro j
  simp [mul_comm]

lemma mix_add (h : ℝ) (hu : RealPacket M u) (hw : RealPacket M w) (y : Packet r) :
    mix M h (u+w) y = mix M h u y + mix M h w y := by
  funext i m z x
  have hs (a : Packet r) (ha : RealPacket M a) :
      Summable (fun j => a i j z x * y i (m-j) z x) :=
    summable_on (ha i).1 fun _ hz => by simp [hz]
  simp only [mix,Pi.add_apply,add_mul,(hs u hu).tsum_add (hs w hw),mul_add]

lemma mix_scale (M : Fin r → Cylinder) (h a : ℝ) (u y : Packet r) :
    mix M h (a • u) y = a • mix M h u y := by
  funext i m z x
  simp only [mix,Pi.smul_apply,Complex.real_smul,mul_assoc,tsum_mul_left]
  rw [mul_left_comm]

lemma mix_real (hd : ∀ i, Strip.Valid (M i) h) (hu : RealPacket M u) (hw : RealPacket M w) :
    RealPacket M (mix M h u w) := by
  have he : mix M h u w = (2:ℝ)⁻¹ •
      (packetSquare M h (u+w) - packetSquare M h u - packetSquare M h w) := by
    change _ = (2:ℝ)⁻¹ • (mix M h (u+w) (u+w) - mix M h u u - mix M h w w)
    rw [mix_add h hu hw,mix_comm M h u (u+w),mix_comm M h w (u+w),mix_add h hu hw,
      mix_add h hu hw,mix_comm M h w u]
    module
  rw [he]
  exact Packets.smul (Packets.sub (Packets.sub (square_real hd (Packets.add hu hw))
    (square_real hd hu)) (square_real hd hw)) _

def product (P : Packets.System v M h) : V M →ₗ[ℝ] V M →ₗ[ℝ] V M :=
  LinearMap.mk₂ ℝ (fun u w : V M => (⟨mix M h u w,mix_real P.valid (real u) (real w)⟩ : V M))
    (fun u w y => Subtype.ext (mix_add h (real u) (real w) _))
    (fun a u w => Subtype.ext (mix_scale M h a _ _))
    (fun u w y => Subtype.ext (by
      change mix M h u (↑w+↑y) = mix M h u w + mix M h u y
      rw [mix_comm,mix_add h (real w) (real y),mix_comm M h w,mix_comm M h y]))
    (fun a u w => Subtype.ext (by
      change mix M h u (a • (w:Packet r)) = a • mix M h u w
      rw [mix_comm,mix_scale,mix_comm M h w]))

end Corner.PacketMaps
