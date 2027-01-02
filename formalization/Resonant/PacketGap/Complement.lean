module
public import Resonant.PacketGap.Estimate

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

lemma pairing (S : Scale) (hF : MFrame v M h A e) (hu : RealPacket M u)
    (hw : RealPacket M w) :
    packetPair u (Packets.project e w) = packetPair (Packets.project e u) w := by
  have he := hF.2.1
  apply mul_left_cancel₀ positive.ne'
  rw [expanded hu (project_real he hw) S,expanded (project_real he hu) hw S,
    ← project_pair he hu (project_orth hF hw S),project_metric he hw (project_orth hF hu S)]

lemma form (P : Packets.System v M h) (hF : MFrame v M h A e) (hu : RealPacket M u)
    (hw : RealPacket M w) :
    packetForm v M h u (Packets.project e w) = packetForm v M h (Packets.project e u) w := by
  have he := hF.2.1
  apply mul_left_cancel₀ positive.ne'
  rw [PacketFrame.form_expanded P hu (project_real he hw),
    PacketFrame.form_expanded P (project_real he hu) hw,
    ← project_pair he hu (P.frame_op hF (project_orth hF hw P.S)),
    P.project_op hF hw (project_orth hF hu P.S)]

lemma commute (P : Packets.System v M h) (hF : MFrame v M h A e) (hw : RealPacket M w)
    (hy : RealPacket M y) (hr : Residual v M h b w y) :
    Residual v M h b (Packets.project e w) (Packets.project e y) := by
  intro z hz
  rw [form P hF hz hw,pairing P.S hF hz hw,pairing P.S hF hz hy,
    hr _ (project_real hF.2.1 hz)]

lemma split_pair (S : Scale) (hF : MFrame v M h A e) (hu : RealPacket M u)
    (hw : RealPacket M w) :
    packetPair u w = (∑ j, coords e u j * coords e w j) +
      packetPair (Packets.project e u) (Packets.project e w) := by
  have he := hF.2.1
  have hp := project_real he hw
  unfold Packets.project at hp ⊢
  rw [PacketFrame.pair_sub S hu (combination he _) hp,pair_sum he _ hp S]
  simp only [show ∀ j, packetPair (e j) (w - packetSum e (coords e w)) = 0
    from project_perp hF hw S,mul_zero,Finset.sum_const_zero,sub_zero]
  rw [pair_symm hu hp S,PacketFrame.pair_sub S hw (combination he _) hu,pair_sum he _ hu S,
    pair_symm hw hu S]
  have hh (j : Fin k) : coords e w j * packetPair (e j) u = coords e u j * coords e w j :=
    mul_comm .. 
  simp_rw [hh]
  ring
  
lemma contract (S : Scale) (hF : MFrame v M h A e) (hw : RealPacket M w) :
    packetPair (Packets.project e w) (Packets.project e w) ≤ packetPair w w := by
  rw [split_pair S hF hw hw]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem off_band (P : Packets.System v M h) (hF : MFrame v M h A e) (hw : RealPacket M w)
    (hy : RealPacket M y) (hr : Residual v M h b w y)
    (hp : 0 ≤ a) (hg : ∀ l u, MMode v M h l u → l ∉ A → a ≤ |l-b|) :
    a^2 * packetPair (Packets.project e w) (Packets.project e w) ≤ packetPair y y := by
  have hz := project_real hF.2.1 hw
  refine le_trans (estimate P hz (project_real hF.2.1 hy) (commute P hF hw hy hr) hp ?_)
    (contract P.S hF hy)
  intro l hl u hu
  exact avoid_of_perp P.S hF (by by_contra hn; exact hl.not_ge (hg _ _ hu hn)) hz
    (project_perp hF hw P.S) u hu

end Corner.PacketGap
