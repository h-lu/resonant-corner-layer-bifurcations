module
public import Resonant.Slow.Approx

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}

lemma mode_operate (hd : Geometry d) (hh : 0 < h) (hu : ClassicalField d (U h))
    (hm : Mode d h (U h) b ψ) (hf : ClassicalField d f) :
    Pairing d ψ (operate (Z d U h) h f) = b * Pairing d ψ f := by
  have hz : ContinuousOn (Z d U h) d.closed :=
    (continuousOn_const.mul ((Counting.cont hu).sub
      (fun _ hx => (hd.mean_smooth _ hx).continuousAt.continuousWithinAt))).div_const h
  have h₁ : IntegrableOn (fun x => -(h^2) * (ψ x * Lap f x)) d.Ω :=
    Counting.int hd (continuousOn_const.mul ((Counting.cont hm.1).mul (Physical.lap_cont hf.1)))
  have h₂ : IntegrableOn (fun x => ψ x * (Z d U h x * f x)) d.Ω :=
    Counting.int hd ((Counting.cont hm.1).mul (hz.mul (Counting.cont hf)))
  have h₃ : IntegrableOn (fun x => -(h^2) * (Lap ψ x * f x)) d.Ω :=
    Counting.int hd (continuousOn_const.mul ((Physical.lap_cont hm.1.1).mul (Counting.cont hf)))
  have he := PulsePrep.exchange hd hm.1 hf
  unfold Pairing at he ⊢
  simp only [operate,mul_add,mul_left_comm (ψ _) (-(h^2))]
  rw [integral_add h₁ h₂,integral_const_mul,he,← integral_const_mul,
    ← integral_add h₃ h₂,← integral_const_mul]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro x hx
  dsimp only
  linear_combination -(f x) * Locality.mode_eq hd hh hu hm (subset_closure hx)

lemma mode_pair (hd : Geometry d) (hψ : ClassicalField d ψ) (hm : Pairing d ψ ψ = 1)
    (hf : ContinuousOn f d.closed) (hc : 0 ≤ C) (he : SupLE d f C) :
    |Pairing d ψ f| ≤ C * Real.sqrt (volume.real d.Ω) := by
  have hh := PulsePrep.pair_bound hd (Counting.cont hψ) hf
  rw [show norm₂ d ψ = 1 by rw [norm₂,hm,Real.sqrt_one],one_mul] at hh
  exact hh.trans (PulsePrep.volume_bound hd hc he)

lemma projected (hd : Geometry d) (hh : 0 < h) (hu : ClassicalField d (U h))
    (hm : Mode d h (U h) b ψ) (hf : ClassicalField d f) (hg : ContinuousOn g d.closed)
    (ha : 0 ≤ a) (he : SupLE d (operate (Z d U h) h f - g) a)
    (hc : 0 ≤ C) (hs : SupLE d f C) :
    |Pairing d ψ g| ≤ (|b| * C+a)*Real.sqrt (volume.real d.Ω) := by
  have hz : ContinuousOn (Z d U h) d.closed :=
    (continuousOn_const.mul ((Counting.cont hu).sub
      (fun _ hx => (hd.mean_smooth _ hx).continuousAt.continuousWithinAt))).div_const h
  have hop : ContinuousOn (operate (Z d U h) h f) d.closed :=
    (continuousOn_const.mul (Physical.lap_cont hf.1)).add (hz.mul (Counting.cont hf))
  have h₁ := mode_pair hd hm.1 hm.2.1 (hop.sub hg) ha he
  have h₂ := mode_pair hd hm.1 hm.2.1 (Counting.cont hf) hc hs
  rw [Compression.pair_symm,← PulsePrep.pair_sub hd hop hg (Counting.cont hm.1),
    Compression.pair_symm d _ ψ,mode_operate hd hh hu hm hf,Compression.pair_symm d g] at h₁
  have hx := (abs_sub_le (Pairing d ψ g) (b * Pairing d ψ f) 0)
  rw [sub_zero,sub_zero,abs_sub_comm,abs_mul] at hx
  rw [add_mul,mul_assoc,add_comm]
  exact hx.trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)))


end Corner.Slow
