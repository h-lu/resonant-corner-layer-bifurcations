module
public import Resonant.FibreMultiplier.Packets
public import Resonant.PacketMaps.Product
public import Resonant.PacketMaps.Inverse
public import Resonant.PacketMaps.TensorTerms
public import Resonant.PacketMaps.Taylor

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PacketMaps.Product
namespace Corner.PacketMaps
open Set Filter Topology MeasureTheory Meridian Packets PacketFrame
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

def axial_mix (M : Fin r → Cylinder) (h : ℝ) (u w : Packet r) : Packet r :=
  fun i m z x => (FibreMultiplier.value (M i) h z x : ℂ) * ∑' j : ℤ, u i j z x * w i (m-j) z x

lemma axial_mix_comm (M : Fin r → Cylinder) (h : ℝ) (u w : Packet r) :
    axial_mix M h u w = axial_mix M h w u := by
  funext i m z x
  unfold axial_mix
  congr 1
  rw [← (Equiv.subLeft m).tsum_eq]
  apply tsum_congr
  intro j
  simp [mul_comm]

lemma axial_mix_add (h : ℝ) (hu : RealPacket M u) (hw : RealPacket M w) (y : Packet r) :
    axial_mix M h (u+w) y = axial_mix M h u y + axial_mix M h w y := by
  funext i m z x
  have hs (a : Packet r) (ha : RealPacket M a) :
      Summable (fun j => a i j z x * y i (m-j) z x) :=
    summable_on (ha i).1 fun _ hz => by simp [hz]
  simp only [axial_mix,Pi.add_apply,add_mul,(hs u hu).tsum_add (hs w hw),mul_add]

lemma axial_mix_scale (M : Fin r → Cylinder) (h a : ℝ) (u y : Packet r) :
    axial_mix M h (a • u) y = a • axial_mix M h u y := by
  funext i m z x
  simp only [axial_mix,Pi.smul_apply,Complex.real_smul,mul_assoc,tsum_mul_left]
  rw [mul_left_comm]

lemma axial_mix_real (hd : ∀ i, Strip.Valid (M i) h) (hu : RealPacket M u) (hw : RealPacket M w) :
    RealPacket M (axial_mix M h u w) := by
  have he : axial_mix M h u w = (2:ℝ)⁻¹ •
      (axial_packetSquare M h (u+w) - axial_packetSquare M h u - axial_packetSquare M h w) := by
    change _ = (2:ℝ)⁻¹ • (axial_mix M h (u+w) (u+w) - axial_mix M h u u - axial_mix M h w w)
    rw [axial_mix_add h hu hw,axial_mix_comm M h u (u+w),axial_mix_comm M h w (u+w),axial_mix_add h hu hw,
      axial_mix_add h hu hw,axial_mix_comm M h w u]
    module
  rw [he]
  exact Packets.smul (Packets.sub (Packets.sub (axial_square_real hd (Packets.add hu hw))
    (axial_square_real hd hu)) (axial_square_real hd hw)) _

def axial_product (P : Packets.System v M h) : V M →ₗ[ℝ] V M →ₗ[ℝ] V M :=
  LinearMap.mk₂ ℝ (fun u w : V M => (⟨axial_mix M h u w,axial_mix_real P.valid (real u) (real w)⟩ : V M))
    (fun u w y => Subtype.ext (axial_mix_add h (real u) (real w) _))
    (fun a u w => Subtype.ext (axial_mix_scale M h a _ _))
    (fun u w y => Subtype.ext (by
      change axial_mix M h u (↑w+↑y) = axial_mix M h u w + axial_mix M h u y
      rw [axial_mix_comm,axial_mix_add h (real w) (real y),axial_mix_comm M h w,axial_mix_comm M h y]))
    (fun a u w => Subtype.ext (by
      change axial_mix M h u (a • (w:Packet r)) = a • axial_mix M h u w
      rw [axial_mix_comm,axial_mix_scale,axial_mix_comm M h w]))
end Corner.PacketMaps

-- Fibre-weighted version of Resonant.PacketMaps.Inverse
namespace Corner.PacketMaps
open Set Filter Topology MeasureTheory Meridian Packets PacketFrame
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

lemma axial_solution (P : Packets.System v M h) (hF : MFrame v M h A e)
    (hc : CoversNull v M h A) (x : E k) :
    let u := frame hF.2.1 x
    AxialModelInverseSquare v M h e x (inverse P hF hc (axial_product P u u)) := by
  intro u
  have ht := (existsUnique P hF hc (axial_product P u u)).choose_spec.1
  exact ⟨real _,ht.1,fun w hw ho => ht.2 ⟨w,hw⟩ ho⟩
end Corner.PacketMaps

-- Fibre-weighted version of Resonant.PacketMaps.TensorTerms
namespace Corner.PacketMaps
open Set Filter Topology MeasureTheory Meridian Packets PacketFrame
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

def axial_cubic (P : Packets.System v M h) (he : ∀ j, RealPacket M (e j)) : Tensor 3 k where
  toFun x := pairing P.S M (axial_product P (frame he (x 0)) (frame he (x 1))) (frame he (x 2)) / 3
  map_update_add' := by
    let dec := (inferInstance : DecidableEq (Fin 3))
    intro di x i u w
    cases Subsingleton.elim dec di
    fin_cases i <;> simp [Function.update,add_div]
  map_update_smul' := by
    let dec := (inferInstance : DecidableEq (Fin 3))
    intro di x i a u
    cases Subsingleton.elim dec di
    fin_cases i <;> simp [Function.update,mul_div_assoc,smul_eq_mul]

def axial_quartic (P : Packets.System v M h) (hF : MFrame v M h A e) (hc : CoversNull v M h A) :
    Tensor 4 k where
  toFun x := -pairing P.S M (axial_product P (frame hF.2.1 (x 0)) (frame hF.2.1 (x 1)))
    (inverse P hF hc (axial_product P (frame hF.2.1 (x 2)) (frame hF.2.1 (x 3)))) / 2
  map_update_add' := by
    let dec := (inferInstance : DecidableEq (Fin 4))
    intro di x i u w
    cases Subsingleton.elim dec di
    fin_cases i <;> simp [Function.update,add_div] <;> exact add_comm _ _
  map_update_smul' := by
    let dec := (inferInstance : DecidableEq (Fin 4))
    intro di x i a u
    cases Subsingleton.elim dec di
    fin_cases i <;> simp [Function.update,smul_eq_mul] <;> rw [neg_div,neg_div,mul_neg,mul_div_assoc]

def axial_terms (P : Packets.System v M h) (hF : MFrame v M h A e) (hc : CoversNull v M h A) :
    (j : ℕ) → E k [×j]→L[ℝ] ℝ
  | 2 => continuousTensor (quadratic P hF.2.1)
  | 3 => continuousTensor (axial_cubic P hF.2.1)
  | 4 => continuousTensor (axial_quartic P hF hc)
  | _ => 0

lemma axial_coefficients (P : Packets.System v M h) (hF : MFrame v M h A e) (hc : CoversNull v M h A)
    (x : E k) :
    AxialModelCoefficients v M h e x (fun j => axial_terms P hF hc j (fun _ => x)) :=
  ⟨rfl,rfl,rfl,rfl,_,axial_solution P hF hc x,rfl⟩
end Corner.PacketMaps

-- Fibre-weighted version of Resonant.PacketMaps.Taylor
namespace Corner.PacketMaps
open Set Filter Topology MeasureTheory Meridian Packets PacketFrame
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}
variable {d : Data N} {U : Family N} {b₀ : Field N} {C : ClusterChart N k} {ε : ℝ}

lemma axial_agree (P : Packets.System v M h) (hF : MFrame v M h A e) (hc : CoversNull v M h A)
    {q q' : ℕ → ℝ} (h₁ : AxialModelCoefficients v M h e x q)
    (h₂ : AxialModelCoefficients v M h e x q') (j : ℕ) (hj : j ≤ 4) : q j = q' j := by
  obtain ⟨h₀,h₁',h₂',h₃,Y,hY,h₄⟩ := h₁
  obtain ⟨g₀,g₁,g₂,g₃,Z,hZ,g₄⟩ := h₂
  obtain ⟨_,_,_,hu,_⟩ := P.axial_inverse hF hc x
  have he := (hu Y hY).trans (hu Z hZ).symm
  subst Z
  interval_cases j
  · exact h₀.trans g₀.symm
  · exact h₁'.trans g₁.symm
  · exact h₂'.trans g₂.symm
  · exact h₃.trans g₃.symm
  · exact h₄.trans g₄.symm
end Corner.PacketMaps
