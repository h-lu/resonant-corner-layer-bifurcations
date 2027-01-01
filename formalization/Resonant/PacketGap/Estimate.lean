module
public import Resonant.PacketGap.Diagonal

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

lemma mass_sum (S : Scale) (hw : RealPacket M w) (i : Fin r) :
    HasSum (fun m => ‖J S.A (fields S w i m)‖^2)
      (∑' m, ⟪fields S w i m,metric S (fields S w) i m⟫_ℂ).re := by
  simpa only [metric,base_norm] using Complex.hasSum_re
    (((sparse_fields S hw).sum (metric S (fields S w)) i).hasSum)

lemma positive_mass (S : Scale) (hw : RealPacket M w) : 0 ≤ packetPair w w := by
  by_cases h : w = 0
  · rw [h]
    simp [packetPair,bracket]
  exact (PacketFrame.pair_pos S hw h).le

lemma estimate (P : Packets.System v M h) (hw : RealPacket M w) (hy : RealPacket M y)
    (hr : Residual v M h b w y) (hp : 0 ≤ a) (ha : ∀ l, |l-b| < a → Avoid v M h l w) :
    a^2 * packetPair w w ≤ packetPair y y := by
  apply (mul_le_mul_iff_right₀ positive).mp
  rw [mul_left_comm,expanded hw hw P.S,expanded hy hy P.S,dot,dot,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact hasSum_le (degree_estimate P hw hy hr hp ha i) ((mass_sum P.S hw i).mul_left _)
    (mass_sum P.S hy i)

theorem near (P : Packets.System v M h) (hw : RealPacket M w) (hy : RealPacket M y)
    (hr : Residual v M h b w y) (hp : 0 < a) (hs : packetPair y y < a^2 * packetPair w w) :
    ∃ l u, MMode v M h l u ∧ |l-b| < a := by
  by_contra! hg
  exact hs.not_ge (estimate P hw hy hr hp.le fun l hl u hu => (hl.not_ge (hg _ _ hu)).elim)

end Corner.PacketGap
