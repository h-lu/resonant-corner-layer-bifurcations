module
public import Resonant.PulsePrep.Box

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}
open Folds Reduce Locality
variable {B₀ : Base N} {Z₀ : ℝ → Field N} {Ξ : ℕ → Controls → ScalarChart N}
  {p₀ : ℝ} {u₀ w₀ : Controls}
variable {Φ Ψ₀ : Controls → Field N} {Z₁ : ℝ → Field N} {R₀ S₀ : Controls → ℝ}

lemma absorb (hh : Down p.H) (C K : ℝ) :
    ∀ᶠ i in atTop, C*(p.H i)^(3*(p.J+i)) ≤ p.S i * (p.H i)^K := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((N:ℝ) + p.D₀ + K + 1)
  have ht : Tendsto (fun i => C*p.H i) atTop (𝓝 0) := by simpa using hh.2.2.const_mul C
  filter_upwards [eventually_ge_atTop n,hh.2.2.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds zero_lt_one)] with i hi he hc
  have hp := hh.1 i
  rw [Pulses.S,← Real.rpow_add hp,← Real.rpow_natCast]
  by_cases hC : 0 ≤ C
  · apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp
      (le_of_lt he) (show ((↑(p.J+i+N) : ℝ) + p.D₀ + K) + 1 ≤ (↑(3*(p.J+i)) : ℝ) by
        push_cast
        linarith [show (n:ℝ) ≤ i by exact_mod_cast hi, Nat.cast_nonneg (α := ℝ) p.J])) hC)
    rw [Real.rpow_add_one hp.ne',mul_comm _ (p.H i),← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (le_of_lt hc)
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (by positivity)).trans (by positivity)

theorem Stage.paired_err (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hd : Geometry d) (hf : Freeze v p d D U A₀ γ p₀ Ξ) (K : ℝ) (l : ℕ) :
    ∀ᶠ i in atTop, ∀ h ∈ Icc (p.H i/2) (2*p.H i),
      SquareBound (fun r => Pairing d ((Ξ i r).ψ 0) (err p d A₀ i l h r))
        (p.S i * (p.H i)^K) := by
  obtain ⟨C,hC,hc⟩ := q.err_jet hd 0 l
  filter_upwards [normalized hd q.built.1 hf,hc,
    absorb q.built.1 (2*C*Real.sqrt (volume.real d.Ω)) K] with i hi he hb h hh
  have hp := q.built.1.1 i
  refine enlarge (hi.pairing hd (L2Box.of_jet hd (by positivity) (he h hh))) ?_
  exact le_trans (le_of_eq (by ring)) hb

lemma positive_S (hh : Down p.H) (i : ℕ) : 0 < p.S i :=
  Real.rpow_pos_of_pos (hh.1 i) _

theorem Stage.ratio_err (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hd : Geometry d) (hf : Freeze v p d D U A₀ γ p₀ Ξ) (K : ℝ) :
    ∀ᶠ i in atTop, SquareBound
      (fun r => Pairing d ((Ξ i r).ψ 0) (err p d A₀ i 0 (p.H i) r) / p.S i) ((p.H i)^K) := by
  filter_upwards [q.paired_err hd hf K 0] with i hi
  have hp := positive_S q.built.1 i
  have he := scale_box (hi _ (middle q.built.1 i)) (p.S i)⁻¹
  rw [abs_of_pos (inv_pos.mpr hp),inv_mul_cancel_left₀ hp.ne'] at he
  simpa only [div_eq_inv_mul] using he


end Corner.PulsePrep
