module
public import Resonant.PacketMaps.Tensor

@[expose] public noncomputable section
namespace Corner.PacketMaps
open Set Filter Topology MeasureTheory Meridian Packets PacketFrame
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

def cubic (P : Packets.System v M h) (he : ∀ j, RealPacket M (e j)) : Tensor 3 k where
  toFun x := pairing P.S M (product P (frame he (x 0)) (frame he (x 1))) (frame he (x 2)) / 3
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

def quartic (P : Packets.System v M h) (hF : MFrame v M h A e) (hc : CoversNull v M h A) :
    Tensor 4 k where
  toFun x := -pairing P.S M (product P (frame hF.2.1 (x 0)) (frame hF.2.1 (x 1)))
    (inverse P hF hc (product P (frame hF.2.1 (x 2)) (frame hF.2.1 (x 3)))) / 2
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

def terms (P : Packets.System v M h) (hF : MFrame v M h A e) (hc : CoversNull v M h A) :
    (j : ℕ) → E k [×j]→L[ℝ] ℝ
  | 2 => continuousTensor (quadratic P hF.2.1)
  | 3 => continuousTensor (cubic P hF.2.1)
  | 4 => continuousTensor (quartic P hF hc)
  | _ => 0

lemma coefficients (P : Packets.System v M h) (hF : MFrame v M h A e) (hc : CoversNull v M h A)
    (x : E k) :
    ModelCoefficients v M h e x (fun j => terms P hF hc j (fun _ => x)) :=
  ⟨rfl,rfl,rfl,rfl,_,solution P hF hc x,rfl⟩

end Corner.PacketMaps
