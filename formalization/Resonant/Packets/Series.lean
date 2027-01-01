module
public import Resonant.Packets.Energy

@[expose] public noncomputable section
namespace Corner.Packets
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g f₀ g₀ : Wave} {U V W : WaveJet} {D : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {r k n : ℕ} {p q : ℝ × ℝ}

open Meridian
variable {M : Fin r → Cylinder} {u w u₀ u₁ : Packet r} {i j : Fin r} {l m d : ℤ}
  {Y Y₀ Y₁ W₀ : FormPacket r} {S : Scale} {α β : ℂ} {e : Fin k → Packet r}
variable {P : System v M h} {ξ η ζ : Coeff S r}

lemma unscale {g : ℤ → ℂ} (h : Summable (fun m => (period:ℂ)*g m)) : Summable g := by
  simpa only [inv_mul_cancel_left₀ period_ne] using h.mul_left (period:ℂ)⁻¹

lemma bracket_sum (hY : realDomain M Y) (hW : realDomain M W₀) (i : Fin r) :
    Summable (fun m => bracket (Y i m).val (W₀ i m).val) := by
  obtain ⟨v,hv⟩ := normalProfiles
  obtain ⟨S,_⟩ := scale hv.1.1
  apply unscale
  refine (summable_inner (sum_val S hY i) (sum_val S hW i)).congr fun m => ?_
  exact (coded S hY i m).val.scalar (coded S hW i m).val

namespace System

variable (P : System v M h)

lemma mode_sum (hY : realDomain M Y) (hW : realDomain M W₀) (i : Fin r) :
    Summable (fun m => ⟪code P.S Y i m,(P.mode i m).T (code P.S W₀ i m)⟫_ℂ) := by
  have h₁ := sum_operator (P.main i) (sum_graph P.S hY i) (sum_graph P.S hW i)
  have h₂ := sum_pair (a := fun m => (m.natAbs:ℝ)^2) (fun _ => sq_nonneg _)
    (sum_degree P.S hY i) (sum_degree P.S hW i)
  refine (h₁.add (h₂.mul_left ((h^2:ℝ):ℂ))).congr fun m => ?_
  rw [P.mode_eq,plus_pair,mul_pow,Complex.ofReal_mul,mul_assoc]

include P in
lemma form_sum (hY : realDomain M Y) (hW : realDomain M W₀) (i : Fin r) :
    Summable (fun m => jetForm v (M i) h m.natAbs (Y i m) (W₀ i m)) := by
  apply unscale
  exact (P.mode_sum hY hW i).congr fun m =>
    (P.form i m (coded P.S hY i m) (coded P.S hW i m)).symm

include P in
theorem series (hY : realDomain M Y) (hW : realDomain M W₀) (i : Fin r) :
    Summable (fun m => bracket (Y i m).val (W₀ i m).val) ∧
    Summable (fun m => jetForm v (M i) h m.natAbs (Y i m) (W₀ i m)) :=
  ⟨bracket_sum hY hW i,P.form_sum hY hW i⟩

end System

lemma pair_embed (u w : Packet r) : fullPair (packetJet u) (packetJet w) = packetPair u w := rfl

lemma form_embed (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (u w : Packet r) :
    fullForm v M h (packetJet u) (packetJet w) = packetForm v M h u w := rfl


end Corner.Packets
