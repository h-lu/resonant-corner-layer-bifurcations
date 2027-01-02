module
public import Resonant.PacketMaps.Inverse
public import Resonant.NormalODE.Tensor

@[expose] public noncomputable section
namespace Corner.PacketMaps
open Set Filter Topology MeasureTheory Meridian Packets PacketFrame
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

abbrev Tensor (n k : ℕ) := (Fin n → E k) →ₘₗ[ℝ] ℝ

lemma t_expand (T : Tensor n k) (x : Fin n → E k) :
    T x = ∑ J : Fin n → Fin k, (∏ i, x i (J i)) * T (fun i => NormalODE.axis (J i)) := by
  have h := T.map_sum (α := fun _ => Fin k) (fun i j => x i j • NormalODE.axis j)
  simp only [NormalODE.decompose] at h
  rw [h]
  exact Finset.sum_congr rfl fun J _ =>
    T.map_smul_univ (fun i => x i (J i)) (fun i => NormalODE.axis (J i))

def continuousTensor (T : Tensor n k) : E k [×n]→L[ℝ] ℝ where
  toMultilinearMap := T
  cont := by
    change Continuous fun x => T x
    rw [funext (t_expand T)]
    exact continuous_finsetSum _ fun J _ =>
      (continuous_finsetProd _ fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) (J i)).continuous.comp
        (continuous_apply i)).mul continuous_const

def quadratic (P : Packets.System v M h) (he : ∀ j, RealPacket M (e j)) : Tensor 2 k where
  toFun x := form P (frame he (x 0)) (frame he (x 1)) / 2
  map_update_add' := by
    intro _ x i u w
    fin_cases i <;> simp [Function.update,add_div]
  map_update_smul' := by
    intro _ x i a u
    fin_cases i <;> simp [Function.update,mul_div_assoc,smul_eq_mul]

end Corner.PacketMaps
