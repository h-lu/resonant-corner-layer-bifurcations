module
public import Resonant.PacketGap.Complement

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

lemma cross (S : Scale) (hu : RealPacket M u) (hw : RealPacket M w) :
    |packetPair u w| ≤ packetPair u u + packetPair w w := by
  have h₀ := positive_mass S hu
  have h₁ := positive_mass S hw
  have h₂ := positive_mass S (Packets.add hu hw)
  have h₃ := positive_mass S (Packets.sub hu hw)
  rw [PacketFrame.pair_add S hu hw (Packets.add hu hw),
    pair_symm hu (Packets.add hu hw) S,pair_symm hw (Packets.add hu hw) S,
    PacketFrame.pair_add S hu hw hu,PacketFrame.pair_add S hu hw hw,pair_symm hw hu S] at h₂
  rw [PacketFrame.pair_sub S hu hw (Packets.sub hu hw),
    pair_symm hu (Packets.sub hu hw) S,pair_symm hw (Packets.sub hu hw) S,
    PacketFrame.pair_sub S hu hw hu,PacketFrame.pair_sub S hu hw hw,pair_symm hw hu S] at h₃
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma projected_rhs (P : Packets.System v M h) (hF : MFrame v M h A e)
    (hw : RealPacket M w) (hy : RealPacket M y) (ho : MPerp e w)
    (hr : ∀ z, RealPacket M z → MPerp e z → packetForm v M h z w = packetPair z y) :
    Residual v M h 0 w (Packets.project e y) := by
  intro z hz
  have hξ := (orth_iff hF.2.1 hw P.S).mpr ho
  rw [zero_mul,sub_zero,pairing P.S hF hz hy,← hr _ (project_real hF.2.1 hz)
    (project_perp hF hz P.S)]
  apply mul_left_cancel₀ positive.ne'
  rw [PacketFrame.form_expanded P hz hw,PacketFrame.form_expanded P
    (project_real hF.2.1 hz) hw,project_pair hF.2.1 hz (P.frame_op hF hξ)]

theorem inverse_bound (P : Packets.System v M h) (hF : MFrame v M h A e)
    (hw : RealPacket M w) (hy : RealPacket M y) (ho : MPerp e w)
    (hr : ∀ z, RealPacket M z → MPerp e z → packetForm v M h z w = packetPair z y)
    (hp : 0 ≤ a) (hg : ∀ l u, MMode v M h l u → |l| ≤ a → l ∈ A) :
    a^2 * packetPair w w ≤ packetPair y y := by
  refine le_trans (estimate P hw (project_real hF.2.1 hy)
    (projected_rhs P hF hw hy ho hr) hp ?_) (contract P.S hF hy)
  intro l hl u hu
  rw [sub_zero] at hl
  exact avoid_of_perp P.S hF (hg _ _ hu hl.le) hw ho u hu

end Corner.PacketGap
