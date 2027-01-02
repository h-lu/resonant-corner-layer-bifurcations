module
public import Resonant.Packets.System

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

def energy (m : ℤ) (U V : WaveJet) : ℝ :=
  jetDistSq U V + (m:ℝ)^2 * waveNorm (U.val-V.val)^2

lemma energy_zero (m : ℤ) (U : WaveJet) :
    energy m U zeroJet = jetDistSq U zeroJet + (m:ℝ)^2 * waveNorm U.val^2 := by
  rw [energy,show zeroJet.val = 0 from rfl,sub_zero]

lemma dist_nonneg (U V : WaveJet) : 0 ≤ jetDistSq U V := by unfold jetDistSq; positivity

lemma energy_nonneg (m : ℤ) (U V : WaveJet) : 0 ≤ energy m U V :=
  add_nonneg (dist_nonneg _ _) (by positivity)

lemma energy_sum (hY : realDomain M Y) (i : Fin r) :
    Summable (fun m => energy m (Y i m) zeroJet) := by
  simp_rw [energy_zero]
  exact (hY i).2

lemma sum_graph (S : Scale) (hY : realDomain M Y) (i : Fin r) :
    Summable (fun m => ‖code S Y i m‖^2) := by
  obtain ⟨C,hC,hb⟩ := upper_jet S
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_)
    ((hY i).2.mul_left (C*period))
  have h := hb (coded S hY i m) (Represents.zero S.A)
  rw [sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (mul_nonneg (zero_le_one.trans hC) positive.le))

lemma sum_val (S : Scale) (hY : realDomain M Y) (i : Fin r) :
    Summable (fun m => ‖J S.A (code S Y i m)‖^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun _ => pow_le_pow_left₀ (norm_nonneg _) (graph_bounds _).1 _) (sum_graph S hY i)

lemma frequency_eq (m : ℤ) : (m.natAbs:ℝ)^2 = (m:ℝ)^2 := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,sq_abs]

lemma sum_degree (S : Scale) (hY : realDomain M Y) (i : Fin r) :
    Summable (fun m : ℤ => (m.natAbs:ℝ)^2 * ‖J S.A (code S Y i m)‖^2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    ((hY i).2.mul_left period)
  rw [frequency_eq,(coded S hY i m).val.norm_sq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (dist_nonneg _ _)) positive.le

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x y : ℤ → E}

lemma sum_pair {a : ℤ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hx : Summable (fun m => a m * ‖x m‖^2)) (hy : Summable (fun m => a m * ‖y m‖^2)) :
    Summable (fun m => (a m:ℂ) * ⟪x m,y m⟫_ℂ) := by
  refine Summable.of_norm_bounded (hx.add hy) (fun m => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (ha m),← mul_add]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℂ) (x m) (y m)).trans
    (by nlinarith [sq_nonneg (‖x m‖-‖y m‖)])) (ha m)

lemma summable_inner (hx : Summable (fun m => ‖x m‖^2)) (hy : Summable (fun m => ‖y m‖^2)) :
    Summable (fun m => ⟪x m,y m⟫_ℂ) := by
  simpa using sum_pair (x := x) (y := y) (a := fun _ => 1) (fun _ => zero_le_one)
    (by simpa using hx) (by simpa using hy)

lemma sum_operator (T : E →L[ℂ] E) (hx : Summable (fun m => ‖x m‖^2))
    (hy : Summable (fun m => ‖y m‖^2)) :
    Summable (fun m => ⟪x m,T (y m)⟫_ℂ) := by
  refine summable_inner hx (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_)
    (hy.mul_left (‖T‖^2)))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _

end


end Corner.Packets
