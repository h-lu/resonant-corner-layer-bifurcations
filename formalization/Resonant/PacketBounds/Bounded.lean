module
public import Resonant.PacketBounds.Degree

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


def Bounded (h C : ℝ) (u : Packet r) :=
  ∀ j m, C < h * (m.natAbs : ℝ) → u j m = 0

lemma Bounded.zero (h C : ℝ) : Bounded h C (0 : Packet r) := fun _ _ _ => rfl

lemma Bounded.mono (hu : Bounded h C u) (he : C ≤ c) : Bounded h c u :=
  fun j m hm => hu j m (he.trans_lt hm)

lemma Bounded.sub (hu : Bounded h C u) (hw : Bounded h C w) : Bounded h C (u-w) := by
  intro j m hm
  rw [Pi.sub_apply,Pi.sub_apply,hu j m hm,hw j m hm,sub_zero]

lemma Bounded.combination (he : ∀ j, Bounded h C (e j)) (x : Corner.E k) :
    Bounded h C (packetSum e x) := by
  intro j m hm
  simp only [packetSum,Finset.sum_apply,Pi.smul_apply,fun i => he i j m hm,smul_zero,Finset.sum_const_zero]

lemma Bounded.square (hu : Bounded h C u) (hh : 0 ≤ h) (M : Fin r → Cylinder) :
    Bounded h (C+C) (packetSquare M h u) := by
  intro j m hm
  have he : convolution (u j) m = 0 := by
    refine convolution_zero fun d => ?_
    by_cases hd : C < h * (d.natAbs : ℝ)
    · exact Or.inl (hu j d hd)
    refine Or.inr (hu j _ ?_)
    have hi : (m.natAbs:ℝ) ≤ (d.natAbs:ℝ) + ((m-d).natAbs:ℝ) := by
      exact_mod_cast (show m.natAbs ≤ d.natAbs + (m-d).natAbs by omega)
    linarith only [hm,hd,mul_le_mul_of_nonneg_left hi hh]
  change Strip.asWave (fun p => multiplier (M j) h p.1 p.2) * convolution (u j) m = 0
  rw [he,mul_zero]

lemma outside (hh : RangeAt v (M j) S h) (hb : b ≤ a)
    (hc : a + |S.d| + 1 ≤ C) (hm : C < h * (m.natAbs : ℝ))
    (hf : ModelTail.Solves v (M j) h (offset h b m) f 0) : f = 0 := by
  have he := hf.2.2 f hf.1
  rw [Quartic.bracket_zero hf.1] at he
  obtain ⟨δ,hδ⟩ := hh.arc
  have ht := ModelTail.coercive hδ hh.scale hf.1 (offset h b m)
  rw [he,Complex.zero_re,zero_add] at ht
  have hi : offset h b m + S.d < 0 := by
    unfold offset
    linarith only [hc,hb,hm,le_abs_self S.d,sq_nonneg (h*(m.natAbs : ℝ)-1/2)]
  apply Quartic.norm_zero hf.1
  by_contra hn
  exact (mul_neg_of_neg_of_pos hi (sq_pos_of_ne_zero hn)).not_ge
    ((div_nonneg (sq_nonneg _) (by norm_num)).trans ht)

theorem supported (P : Packets.System v M h) (hu : RealPacket M u) (hy : RealPacket M y)
    (he : PacketGap.Residual v M h b u y) (hh : ∀ j, RangeAt v (M j) S h)
    (hb : b ≤ a) (hc : a + |S.d| + 1 ≤ C) (hw : Bounded h C y) : Bounded h C u := by
  intro j m hm
  have hs := solves P hu hy he j m
  rw [hw j m hm] at hs
  exact outside (hh j) hb hc hm hs

def clipped (h C b : ℝ) (m : ℤ) := if h * (m.natAbs : ℝ) ≤ C then offset h b m else 0

lemma clipped_le (hh : 0 ≤ h) (hb : |b| ≤ a) (C : ℝ) (m : ℤ) :
    |clipped h C b m| ≤ a + C^2 := by
  rw [clipped]
  split
  next hi =>
    refine (abs_sub _ _).trans (add_le_add hb ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) hi _
  rw [abs_zero]
  exact add_nonneg ((abs_nonneg _).trans hb) (sq_nonneg _)

lemma clipped_solves (P : Packets.System v M h) (hu : RealPacket M u) (hy : RealPacket M y)
    (he : PacketGap.Residual v M h b u y) (hw : Bounded h C u) (j : Fin r) (m : ℤ) :
    ModelTail.Solves v (M j) h (clipped h C b m) (u j m) (y j m) := by
  have hh := solves P hu hy he j m
  refine ⟨hh.1,hh.2.1,fun g hg => ?_⟩
  rw [← hh.2.2 g hg,clipped]
  split
  · rfl
  next hi =>
    simp only [GraphBounds.discrepancy,hw j m (lt_of_not_ge hi),Quartic.bracket_zero hg,mul_zero]

end Corner.PacketBounds
