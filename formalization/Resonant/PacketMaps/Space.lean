module
public import Resonant.PacketFrame.Basis

@[expose] public noncomputable section
namespace Corner.PacketMaps
open Set Filter Topology MeasureTheory Meridian Packets PacketFrame
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

def space (M : Fin r → Cylinder) : Submodule ℝ (Packet r) where
  carrier := {u | RealPacket M u}
  zero_mem' := Packets.zero M
  add_mem' := Packets.add
  smul_mem' := fun a _ hu => Packets.smul hu a

abbrev V (M : Fin r → Cylinder) := ↥(space M)

lemma real (u : V M) : RealPacket M (u : Packet r) := u.property

def pairing (S : Scale) (M : Fin r → Cylinder) : V M →ₗ[ℝ] V M →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u w => packetPair (u : Packet r) w)
    (fun u w y => pair_add S (real u) (real w) (real y))
    (fun a u w => pair_scale S (real u) a (real w))
    (fun u w y => by
      rw [pair_symm (real u) (real (w+y)) S,pair_symm (real u) (real w) S,
        pair_symm (real u) (real y) S]
      exact pair_add S (real w) (real y) (real u))
    (fun a u w => by
      rw [pair_symm (real u) (real (a • w)) S,pair_symm (real u) (real w) S]
      exact pair_scale S (real w) a (real u))

def form (P : Packets.System v M h) : V M →ₗ[ℝ] V M →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u w => packetForm v M h (u : Packet r) w)
    (fun u w y => form_add P (real u) (real w) (real y))
    (fun a u w => form_scale P (real u) a (real w))
    (fun u w y => by
      rw [form_swap P (real u) (real (w+y)),form_swap P (real u) (real w),
        form_swap P (real u) (real y)]
      exact form_add P (real w) (real y) (real u))
    (fun a u w => by
      rw [form_swap P (real u) (real (a • w)),form_swap P (real u) (real w)]
      exact form_scale P (real w) a (real u))

def frame (he : ∀ j, RealPacket M (e j)) : E k →ₗ[ℝ] V M where
  toFun x := ⟨packetSum e x,combination he x⟩
  map_add' x y := by
    apply Subtype.ext
    change packetSum e (x+y) = packetSum e x + packetSum e y
    simp [packetSum,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    apply Subtype.ext
    change packetSum e (a • x) = a • packetSum e x
    simp [packetSum,smul_smul,Finset.smul_sum]

end Corner.PacketMaps
