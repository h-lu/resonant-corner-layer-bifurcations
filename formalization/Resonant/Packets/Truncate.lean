module
public import Resonant.Packets.Synthesis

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

def step (n : ℕ) : ℝ := 1/(n+1)

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

lemma smooth_exists (S : Scale) (n : ℕ) (y : graph S.A) :
    ∃ z, Rapid (S := S) z ∧ ‖y-z‖ ≤ step n * ‖y‖ := by
  by_cases hy : y = 0
  · exact ⟨0,rapid_zero S,by simp [hy]⟩
  obtain ⟨f,hf,hb⟩ := approximate S y (mul_pos (step_pos n) (_root_.norm_pos_iff.mpr hy))
  exact ⟨_,rapid_lift _ hf,hb.le⟩

def approx (S : Scale) (n : ℕ) (y : graph S.A) := (smooth_exists S n y).choose

lemma approx_rapid (S : Scale) (n : ℕ) (y : graph S.A) : Rapid (approx S n y) :=
  (smooth_exists S n y).choose_spec.1

lemma approx_error (S : Scale) (n : ℕ) (y : graph S.A) : ‖y-approx S n y‖ ≤ step n * ‖y‖ :=
  (smooth_exists S n y).choose_spec.2

def balance (S : Scale) (n : ℕ) (y : graph S.A) :=
  (Complex.ofReal (2⁻¹)) • (approx S n y + reflect S (approx S n (reflect S y)))

lemma balance_rapid (S : Scale) (n : ℕ) (y : graph S.A) : Rapid (balance S n y) :=
  ((approx_rapid _ _ _).add (approx_rapid _ _ _).reflect).smul _

lemma balance_mirror (S : Scale) (n : ℕ) (y : graph S.A) :
    balance S n (reflect S y) = reflect S (balance S n y) := by
  rw [balance,balance,reflect_twice,reflect_scale,reflect_add,reflect_twice,add_comm]

lemma balance_error (S : Scale) (n : ℕ) (y : graph S.A) :
    ‖y-balance S n y‖ ≤ step n * ‖y‖ := by
  have he : y-balance S n y = (Complex.ofReal (2⁻¹)) •
      ((y-approx S n y) + reflect S (reflect S y - approx S n (reflect S y))) := by
    rw [reflect_sub,reflect_twice,balance,Complex.ofReal_inv,Complex.ofReal_ofNat]
    module
  rw [he,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [reflect_norm]
  have h := approx_error S n (reflect S y)
  rw [reflect_norm] at h
  linarith only [approx_error S n y,h]

lemma balance_zero (S : Scale) (n : ℕ) : balance S n 0 = 0 := by
  have h := balance_error S n 0
  simpa using h

def cut (S : Scale) (n : ℕ) (ξ : Coeff S r) : Coeff S r :=
  fun i m => if m.natAbs ≤ n then balance S n (ξ i m) else 0

lemma cut_real (hξ : RealCoeff M ξ) (n : ℕ) : RealCoeff M (cut S n ξ) := by
  intro i m
  unfold cut
  rw [Int.natAbs_neg,(hξ i m).1]
  by_cases hm : m.natAbs ≤ n
  · simp only [hm,ite_true,balance_mirror]
    exact ⟨trivial,fun hp hk => by rw [(hξ i m).2 hp hk,balance_zero]⟩
  simp [hm,reflect_zero]

lemma cut_packet (hξ : RealCoeff M ξ) (n : ℕ) :
    ∃ u, RealPacket M u ∧ fields S u = cut S n ξ := by
  refine synthesize (cut_real hξ n) (fun i m => ?_) (fun i => finite_cut n fun m hm => ?_)
  · rw [cut]
    split
    · exact balance_rapid _ _ _
    · exact rapid_zero S
  · simp [cut,hm.not_ge]


end Corner.Packets
