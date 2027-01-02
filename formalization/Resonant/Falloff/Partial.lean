module
public import Resonant.Falloff.Gradient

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


lemma Light.gradient (hf : Light F) (hb : 0 < b) :
    ∃ C > 0, ∀ p : Plane, ‖fderiv ℝ (swap F) p‖ ≤ C * Real.exp (-(b*|p.1|)) := by
  obtain ⟨D,hD,hd⟩ := ball hf.fast hb
  obtain ⟨A,hA,ha⟩ := first_bound hf.pulse
  obtain ⟨B,hB,hb⟩ := second_bound hf.pulse
  refine ⟨(2+B+A)*D,by positivity,fun p => ?_⟩
  rw [mul_assoc]
  rcases le_total (D * Real.exp (-(b*|p.1|))) 1 with h|h
  · exact (JetPull.gradient_bound one_pos (by positivity) h
      (fun _ _ => hf.pulse.reg.contDiffAt) (hd p) (fun q _ => hb q)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA.le) (by positivity))
  exact (ha p).trans ((le_add_of_nonneg_left (by positivity : 0 ≤ 2+B)).trans
    (le_mul_of_one_le_right (by positivity) h))

lemma Light.direction (hf : Light F) {p : Plane} (hp : ‖p‖ = 1) :
    Fast (fun x z => fderiv ℝ (swap F) (z,x) p) := by
  intro b hb
  obtain ⟨C,hC,h⟩ := hf.gradient hb
  refine ⟨C,hC,fun x z => ?_⟩
  exact ((fderiv ℝ (swap F) (z,x)).le_opNorm p).trans (by rw [hp,mul_one]; exact h (z,x))

lemma Light.deriv (hf : Light F) : Light (normal F) := by
  refine ⟨hf.pulse.deriv,?_⟩
  have ht := hf.direction (p := (1,0)) (by simp [Prod.norm_def])
  rw [hf.pulse.split] at ht
  simpa [Envelope.insert,swap] using ht

lemma Light.angle (hf : Light F) : Light (circle F) := by
  refine ⟨hf.pulse.angle,?_⟩
  have ht := hf.direction (p := (0,1)) (by simp [Prod.norm_def])
  rw [hf.pulse.split] at ht
  simpa [Envelope.insert,swap] using ht


end Corner.Falloff
