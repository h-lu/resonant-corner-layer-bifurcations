module
public import Resonant.ModelTail.Gate

@[expose] public noncomputable section
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets


def offset (h b : ℝ) (m : ℤ) := b - (h * m.natAbs)^2

lemma mode_pair (P : Packets.System v M h) (hu : RealPacket M u) (hy : RealPacket M y)
    (j : Fin r) (m : ℤ) (b : ℝ) (hg : rapidWave g) :
    ⟪Meridian.lift P.S hg,
      PacketGap.op P b (fields P.S u) j m - metric P.S (fields P.S y) j m⟫_ℂ =
    (period:ℂ) * (GraphBounds.discrepancy v (M j) h (offset h b m) g (u j m) -
      bracket g (y j m)) := by
  have hl := lifted P.S hg
  have hu' := lifted P.S (rapid hu j m)
  have hy' := lifted P.S (rapid hy j m)
  have ht := (P.valid j).form P.matchProfile 0 hl hu'
  simp only [Strip.operator,plus_pair,Nat.cast_zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,Complex.ofReal_zero,zero_mul,add_zero] at ht
  rw [PacketGap.at_mode,PacketGap.shift_apply,metric,field_at P.S hu,field_at P.S hy,
    inner_sub_right,inner_sub_right,inner_scale_right,P.mode_eq,plus_pair,
    System.main,← ht,base_pair,base_pair,hl.val.scalar hu'.val,hl.val.scalar hy'.val]
  simp only [GraphBounds.discrepancy,cylinderForm,offset,Complex.ofReal_sub,waveJet]
  ring

lemma solves (P : Packets.System v M h) (hu : RealPacket M u) (hy : RealPacket M y)
    (he : PacketGap.Residual v M h b u y) (j : Fin r) (m : ℤ) :
    ModelTail.Solves v (M j) h (offset h b m) (u j m) (y j m) := by
  refine ⟨rapid hu j m,rapid hy j m,fun g hg => ?_⟩
  have hh := mode_pair P hu hy j m b hg
  rw [PacketGap.strong P hu hy he,sub_self,inner_zero_right] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left period_ne)

lemma homogeneous (hu : MMode v M h b u) : PacketGap.Residual v M h b u 0 := by
  intro g hg
  rw [hu.2.2 g hg,sub_self]
  simp [packetPair,bracket]

lemma mass_le (S : Scale) (hu : RealPacket M u) (j : Fin r) (m : ℤ) :
    waveNorm (u j m)^2 ≤ packetPair u u := by
  apply le_of_mul_le_mul_left _ Meridian.positive
  rw [expanded hu hu S]
  have he := (sparse_fields S hu).nonneg (metric S (fields S u))
    (fun i m => by simp only [metric,base_norm]; positivity) j m
  rw [metric,base_norm,field_val S hu,(read (mem (rapid hu j m))).norm_sq] at he
  exact he

end Corner.PacketBounds
