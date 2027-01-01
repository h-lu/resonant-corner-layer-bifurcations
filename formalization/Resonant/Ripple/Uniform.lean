module
public import Resonant.Flux.Conjugate
public import Resonant.Carrier.Phase
public import Resonant.Envelope.Correct
public import Resonant.Envelope.Phase

@[expose] public noncomputable section
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}


def Limited (d : ι → ℂ) := ∃ C > 0, ∀ y, ‖d y‖ ≤ C

lemma Limited.const (α : ℂ) : Limited (fun _ : ι => α) :=
  ⟨‖α‖+1,by positivity,fun _ => le_add_of_nonneg_right zero_le_one⟩

lemma Limited.mul (hd : Limited d) (he : Limited e) : Limited (fun y => d y * e y) := by
  obtain ⟨C,hC,h⟩ := hd
  obtain ⟨D,hD,g⟩ := he
  exact ⟨C*D,by positivity,fun y => factors (h y) (g y)⟩

inductive FiniteWaves : (ι → Wave) → Prop where
  | fixed {f : Wave} (hf : rapidWave f) : FiniteWaves (fun _ => f)
  | add {F G₀ : ι → Wave} (hF : FiniteWaves F) (hG : FiniteWaves G₀) : FiniteWaves (fun y => F y + G₀ y)
  | scale {d : ι → ℂ} {F : ι → Wave} (hd : Limited d) (hF : FiniteWaves F) : FiniteWaves (fun y => d y • F y)

namespace FiniteWaves

lemma rapid (hf : FiniteWaves F) (y : ι) : rapidWave (F y) := by
  induction hf with
  | fixed h => exact h
  | add _ _ i j => exact add_rapid i j
  | scale _ _ i => exact smul_rapid i _

lemma bound (hf : FiniteWaves F) (j : ℕ) :
    ∃ C > 0, ∀ y z x, (1+|z|)^j * ‖F y z x‖ ≤ C := by
  induction hf with
  | fixed h =>
    obtain ⟨C,hC,hb⟩ := fast h j
    exact ⟨C,hC,fun _ => hb⟩
  | add _ _ i k =>
    obtain ⟨C,hC,h⟩ := i
    obtain ⟨D,hD,g⟩ := k
    refine ⟨C+D,by positivity,fun y z x => ?_⟩
    exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans
      ((mul_add ..).le.trans (add_le_add (h y z x) (g y z x)))
  | @scale d F hd _ i =>
    obtain ⟨C,hC,h⟩ := i
    obtain ⟨D,hD,g⟩ := hd
    refine ⟨D*C,by positivity,fun y z x => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_left_comm ((1+|z|)^j)]
    exact mul_le_mul (g y) (h y z x) (by positivity) hD.le

lemma sub (hf : FiniteWaves F) (hg : FiniteWaves G₀) : FiniteWaves (fun y => F y - G₀ y) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (scale (Limited.const (-1)) hg)

end FiniteWaves


end Corner.Ripple
