module
public import Resonant.Packets.Truncate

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
variable {y y₁ : H} {u₂ v₂ w₂ : graph S.A}

lemma error_bound (hu : Represents u₂ U) (hv : Represents v₂ V) (m : ℤ) :
    energy m U V ≤ (1+(m:ℝ)^2) * ‖u₂-v₂‖^2 / period := by
  rw [le_div_iff₀ positive,energy,mul_comm,mul_add,add_mul,one_mul,
    mul_left_comm period ((m:ℝ)^2),← (hu.val.sub hv.val).norm_sq,← map_sub]
  exact add_le_add (lower_jet (S := S) hu hv)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (graph_bounds _).1 2)
      (sq_nonneg _))

lemma step_bound (hm : m.natAbs ≤ n) :
    (1+(m:ℝ)^2) * (step n)^2 ≤ 1 := by
  have hh : (m.natAbs:ℝ) ≤ n := by exact_mod_cast hm
  rw [step,div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),
    one_mul,← frequency_eq]
  nlinarith [Nat.cast_nonneg (α := ℝ) m.natAbs]

lemma cost_bound (hY : realDomain M Y) (hu : RealPacket M u)
    (he : fields S u = cut S n (code S Y)) (i : Fin r) (m : ℤ) :
    energy m (Y i m) (packetJet u i m) ≤
      ‖code S Y i m‖^2 / period + energy m (Y i m) zeroJet := by
  have h₀ : code S (packetJet u) i m = cut S n (code S Y) i m := congrFun (congrFun he i) m
  rw [cut] at h₀
  split at h₀
  next hm =>
    refine le_add_of_le_of_nonneg ?_ (energy_nonneg _ _ _)
    refine (error_bound (coded S hY i m) (coded S (embedded hu) i m) m).trans ?_
    rw [h₀]
    apply div_le_div_of_nonneg_right _ positive.le
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (balance_error S n _) 2) (by positivity)).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) (step_bound hm)
  next hm =>
    have h : u i m = 0 := by
      have h' : fields S u i m = 0 := h₀
      have hi := field_val S hu i m
      rw [h',map_zero] at hi
      exact rapid_ext (rapid hu i m) zero_rapid ((hi ▸ read (mem (rapid hu i m)) :
        Rep (0:H) (u i m)).unique Rep.zero)
    rw [packetJet,h,jet_zero]
    exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) positive.le)

lemma balance_limit (S : Scale) (y : graph S.A) :
    Tendsto (fun n => ‖y-balance S n y‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun n => balance_error S n y)
    (by simpa only [step,zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖y‖))

lemma cost_limit {u : ℕ → Packet r} (hY : realDomain M Y) (hu : ∀ n, RealPacket M (u n))
    (he : ∀ n, fields S (u n) = cut S n (code S Y)) (i : Fin r) (m : ℤ) :
    Tendsto (fun n => energy m (Y i m) (packetJet (u n) i m)) atTop (𝓝 0) := by
  have ht := (((balance_limit S (code S Y i m)).pow 2).const_mul (1+(m:ℝ)^2)).div_const period
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => energy_nonneg _ _ _) ?_ ht
  filter_upwards [eventually_ge_atTop m.natAbs] with n hn
  have hh : code S (packetJet (u n)) i m = balance S n (code S Y i m) := by
    change fields S (u n) i m = _
    rw [he,cut,ite_eq_left hn]
  have h := error_bound (coded S hY i m) (coded S (embedded (hu n)) i m) m
  rw [hh] at h
  exact h



lemma component_limit {u : ℕ → Packet r} (hY : realDomain M Y) (hu : ∀ n, RealPacket M (u n))
    (he : ∀ n, fields S (u n) = cut S n (code S Y)) (i : Fin r) :
    Tendsto (fun n => ∑' m, energy m (Y i m) (packetJet (u n) i m)) atTop (𝓝 0) := by
  have hb := ((sum_graph S hY i).div_const period).add (energy_sum hY i)
  have ht := tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ))
    (f := fun n m => energy m (Y i m) (packetJet (u n) i m)) hb (cost_limit hY hu he i)
    (Eventually.of_forall fun n m => by
      rw [Real.norm_of_nonneg (energy_nonneg _ _ _)]
      exact cost_bound hY (hu n) (he n) i m)
  simpa only [tsum_zero] using ht

theorem density (S : Scale) (hY : realDomain M Y) (hε : 0 < ε) :
    ∃ u, RealPacket M u ∧ packetDistanceSq Y (packetJet u) < ε^2 := by
  choose u hu he using cut_packet (real_code S hY)
  have ht : Tendsto (fun n => packetDistanceSq Y (packetJet (u n))) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (Finset.univ : Finset (Fin r)) (fun i _ => component_limit hY hu he i)
    rw [Finset.sum_const_zero] at hh
    exact hh
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  exact ⟨_,hu n,hn⟩


end Corner.Packets
