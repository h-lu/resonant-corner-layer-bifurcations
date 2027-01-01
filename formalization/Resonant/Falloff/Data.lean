module
public import Resonant.Envelope.Correct
public import Resonant.JetPull.Ball

@[expose] public noncomputable section
namespace Corner.Falloff
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}

open Envelope
variable {A B R D σ τ : ℝ}


def Fast (F : ℝ → Line) :=
  ∀ b > (0:ℝ), ∃ C > 0, ∀ x z, |F x z| ≤ C * Real.exp (-(b*|z|))

structure Light (F : ℝ → Line) : Prop where
  pulse : Pulse F
  fast : Fast F

lemma ground (hv : Calibrated v) : Light (row v.φ) :=
  ⟨base hv,fun b hb => by
    obtain ⟨C,hC,h⟩ := hv.tail.value.bound hv.smooth.continuous b hb
    exact ⟨C,hC,fun _ => h⟩⟩

lemma Light.sub (hf : Light F) (hg : Light G) : Light (F-G) := by
  refine ⟨hf.pulse.sub hg.pulse,fun b hb => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.fast b hb
  obtain ⟨D,hD,h'⟩ := hg.fast b hb
  refine ⟨C+D,by positivity,fun x z => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h x z) (h' x z))

lemma bounded (ha : Envelope.Smooth a) : ∃ C > 0, ∀ x, |a x| ≤ C := by
  obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ha.1.continuous.continuousOn (s := Icc 0 period))
  refine ⟨|C|+1,by positivity,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := ha.2.exists_mem_Ico₀ Meridian.positive x
  rw [he]
  exact (h y (Ico_subset_Icc_self hy)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

lemma Light.scale (hf : Light F) (ha : Envelope.Smooth a) : Light (fun x z => a x * F x z) := by
  refine ⟨hf.pulse.scale ha,fun b hb => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.fast b hb
  obtain ⟨D,hD,h'⟩ := bounded ha
  refine ⟨D*C,by positivity,fun x z => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (h' _) (h x z) (abs_nonneg _) hD.le

lemma polynomial (hf : Symbolic l F) :
    ∃ n : ℕ, ∃ C > 0, ∀ x z, |F x z| ≤ C * (1+|z|)^n := by
  obtain ⟨C,hC,hb⟩ := hf.1.bound.weight (subset_univ (Icc 0 period)) isCompact_Icc
  refine ⟨l.toNat,C,hC,fun x z => ?_⟩
  obtain ⟨y,hy,he⟩ := hf.2.exists_mem_Ico₀ Meridian.positive x
  rw [he,← zpow_natCast]
  exact (hb y (Ico_subset_Icc_self hy) z).trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by omega)) hC.le)


end Corner.Falloff
