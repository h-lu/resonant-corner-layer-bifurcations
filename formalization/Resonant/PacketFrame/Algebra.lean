module
public import Resonant.Packets.Weak

@[expose] public noncomputable section
namespace Corner.PacketFrame
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

lemma form_expanded (P : Packets.System v M h) (hu : RealPacket M u) (hw : RealPacket M w) :
    period * packetForm v M h u w = dot (fields P.S u) (P.operate (fields P.S w)) :=
  P.full_form (embedded hu) (embedded hw)

lemma form_swap (P : Packets.System v M h) (hu : RealPacket M u) (hw : RealPacket M w) :
    packetForm v M h u w = packetForm v M h w u :=
  P.form_symm (embedded hu) (embedded hw)

lemma form_sum (P : Packets.System v M h) (he : ∀ j, RealPacket M (e j)) (x : E k)
    (hw : RealPacket M w) :
    packetForm v M h (packetSum e x) w = ∑ j, x j * packetForm v M h (e j) w := by
  apply mul_left_cancel₀ positive.ne'
  rw [form_expanded P (combination he x) hw,dot_fields_sum he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm,form_expanded P (he j) hw]

lemma pair_add (S : Scale) (hu : RealPacket M u) (hw : RealPacket M w) (hy : RealPacket M y) :
    packetPair (u+w) y = packetPair u y + packetPair w y := by
  apply mul_left_cancel₀ positive.ne'
  rw [expanded (add hu hw) hy S,dot_fields_add hu hw,mul_add,expanded hu hy S,expanded hw hy S]

lemma pair_sub (S : Scale) (hu : RealPacket M u) (hw : RealPacket M w) (hy : RealPacket M y) :
    packetPair (u-w) y = packetPair u y - packetPair w y := by
  apply mul_left_cancel₀ positive.ne'
  rw [expanded (sub hu hw) hy S,dot_fields_sub hu hw,mul_sub,expanded hu hy S,expanded hw hy S]

lemma pair_scale (S : Scale) (hu : RealPacket M u) (a : ℝ) (hy : RealPacket M y) :
    packetPair (a•u) y = a * packetPair u y := by
  apply mul_left_cancel₀ positive.ne'
  rw [expanded (smul hu a) hy S,fields_scale _ hu,dot_scale_left,mul_left_comm,expanded hu hy S]

lemma form_add (P : Packets.System v M h) (hu : RealPacket M u) (hw : RealPacket M w) (hy : RealPacket M y) :
    packetForm v M h (u+w) y = packetForm v M h u y + packetForm v M h w y := by
  apply mul_left_cancel₀ positive.ne'
  rw [form_expanded P (add hu hw) hy,dot_fields_add hu hw,mul_add,form_expanded P hu hy,form_expanded P hw hy]

lemma form_sub (P : Packets.System v M h) (hu : RealPacket M u) (hw : RealPacket M w) (hy : RealPacket M y) :
    packetForm v M h (u-w) y = packetForm v M h u y - packetForm v M h w y := by
  apply mul_left_cancel₀ positive.ne'
  rw [form_expanded P (sub hu hw) hy,dot_fields_sub hu hw,mul_sub,form_expanded P hu hy,form_expanded P hw hy]

lemma form_scale (P : Packets.System v M h) (hu : RealPacket M u) (a : ℝ) (hy : RealPacket M y) :
    packetForm v M h (a•u) y = a * packetForm v M h u y := by
  apply mul_left_cancel₀ positive.ne'
  rw [form_expanded P (smul hu a) hy,fields_scale _ hu,dot_scale_left,mul_left_comm,form_expanded P hu hy]

lemma pair_pos (S : Scale) (hu : RealPacket M u) (hn : u ≠ 0) : 0 < packetPair u u := by
  have h : fields S u ≠ 0 := fun he =>
    hn (field_injective hu (Packets.zero M) S (he.trans (fields_zero S _).symm))
  have ht := metric_pos (sparse_fields S hu) h
  rw [← expanded hu hu S] at ht
  exact pos_of_mul_pos_right ht positive.le

end Corner.PacketFrame
