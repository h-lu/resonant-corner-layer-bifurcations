module
public import Resonant.PacketGap.Range

@[expose] public noncomputable section
namespace Corner.PacketGap
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

variable {i : Fin r} {m : ℤ} {ξ η ζ : Packets.Coeff P.S r}

def Residual (v : Normal) (M : Fin r → Cylinder) (h b : ℝ) (w y : Packet r) :=
  ∀ z, RealPacket M z → packetForm v M h z w - b * packetPair z w = packetPair z y

lemma strong (P : Packets.System v M h) (hw : RealPacket M w) (hy : RealPacket M y)
    (hr : Residual v M h b w y) :
    op P b (fields P.S w) = metric P.S (fields P.S y) := by
  refine sub_eq_zero.mp (detect ((real_shift (P := P) (conj_field P.S hw) b).sub
    (conj_field P.S hy).metric) (fun z hz => ?_))
  rw [(sparse_fields P.S hz).dot_sub,op,(sparse_fields P.S hz).dot_sub,
    ← PacketFrame.form_expanded P hz hw,dot_scale,← expanded hz hw,← expanded hz hy,
    mul_left_comm b,← mul_sub,hr z hz,sub_self]

lemma diagonal {D : Problem S} {p q x : graph S.A} (he : D.Eigen a x)
    (hr : (shift D b).T p = base S q) :
    ⟪J S.A x,J S.A q⟫_ℂ = ((a-b:ℝ):ℂ) * ⟪J S.A x,J S.A p⟫_ℂ := by
  rw [← base_pair,← hr,shift_apply,inner_sub_right,← D.symm,inner_scale_right,base_pair,
    show D.T x = _ from he,inner_scale_left,Complex.conj_ofReal,dual_pair',Complex.ofReal_sub,sub_mul]

lemma degree_estimate (P : Packets.System v M h) (hw : RealPacket M w) (hy : RealPacket M y)
    (hr : Residual v M h b w y) (hp : 0 ≤ a) (ha : ∀ l, |l-b| < a → Avoid v M h l w)
    (i : Fin r) (m : ℤ) :
    a ^ 2 * ‖J P.S.A (fields P.S w i m)‖ ^ 2 ≤ ‖J P.S.A (fields P.S y i m)‖ ^ 2 := by
  obtain ⟨D⟩ := resolve (P.mode i m)
  have ht := congrFun (congrFun (strong P hw hy hr) i) m
  rw [at_mode] at ht
  refine hasSum_le (fun j => ?_) ((sq_sum D.basis _).mul_left (a^2)) (sq_sum D.basis _)
  rw [← D.image,diagonal (D.eig j) (show (shift (P.mode i m) b).T _ = base P.S _ from ht),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  by_cases hj : |D.val j - b| < a
  · rw [orthogonal hw (ha _ hj) (D.eig j),norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (not_lt.mp hj) _) (sq_nonneg _)

end Corner.PacketGap
