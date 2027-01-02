module
public import Resonant.Strip.Positivity

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}
variable {u₀ u₁ : Triple} {i₀ j₀ : Axis} {r : Row} {P Q : Matrix}


lemma sphere_ne {u : Triple} (hu : u ∈ Metric.sphere (0:Triple) 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

lemma Valid.on_sphere (d : Valid M h) (S : Scale) (ha : ∀ p ∈ box h, 0 < fV M h p + a) :
    ∃ c > 0, ∀ p ∈ box h, ∀ u ∈ Metric.sphere (0:Triple) 1,
      c * size S p u ≤ localEnergy M h p u + a*‖u 0‖^2 := by
  let g (t : Plane × Triple) :=
    (localEnergy M h t.1 t.2 + a * ‖t.2 0‖^2) / size S t.1 t.2
  have hg : ContinuousOn g (compactSet h) :=
    (d.cont.add (continuousOn_const.mul
      (((continuous_apply (0:Axis)).comp continuous_snd).norm.pow 2).continuousOn)).div
      (continuous_size S).continuousOn (fun _ ht => (size_pos _ _ (sphere_ne ht.2)).ne')
  by_cases ht : (compactSet h).Nonempty
  · obtain ⟨t,ht,hmin⟩ := (isCompact_set h).exists_isMinOn ht hg
    refine ⟨g t,div_pos (d.strict (in_box ht.1) (ha _ ht.1) (sphere_ne ht.2))
      (size_pos _ _ (sphere_ne ht.2)),fun p hp u hu => ?_⟩
    rw [← le_div_iff₀ (size_pos S p (sphere_ne hu))]
    change g t ≤ g (p,u)
    exact hmin ⟨hp,hu⟩
  · exact ⟨1,one_pos,fun p hp u hu => (ht ⟨(p,u),hp,hu⟩).elim⟩

lemma size_smul (S : Scale) (p : Plane) (y : ℂ) (u : Triple) :
    size S p (y • u) = ‖y‖^2 * size S p u := by
  simp only [size,Pi.smul_apply,norm_smul,mul_pow]
  ring

lemma energy_smul (M : Cylinder) (h : ℝ) (p : Plane) (y : ℂ) (u : Triple) :
    localEnergy M h p (y • u) = ‖y‖^2 * localEnergy M h p u := by
  have h₁ (z : ℂ) : (y • u) 1 - z*(y • u) 0 = y*(u 1 - z*u 0) := by
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have h₂ (z w : ℂ) :
      (y • u) 2 - z*(y • u) 1 - w*(y • u) 0 = y*(u 2 - z*u 1 - w*u 0) := by
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [localEnergy,h₁,h₂,localEnergy]
  simp only [Pi.smul_apply,norm_smul,norm_mul,mul_pow]
  ring

lemma Valid.local_bound (d : Valid M h) (S : Scale) (ha : ∀ p ∈ box h, 0 < fV M h p + a) :
    ∃ c > 0, ∀ p ∈ box h, ∀ u,
      c * size S p u ≤ (polar (curved M h p) u u).re + a*‖u 0‖^2 := by
  obtain ⟨c,hc,h⟩ := d.on_sphere S ha
  refine ⟨c,hc,fun p hp u => ?_⟩
  rw [curved_diag]
  by_cases hu : u = 0
  · subst u
    simp [size,localEnergy]
  let y := (‖u‖:ℂ)⁻¹
  have hn : y • u ∈ Metric.sphere (0:Triple) 1 := by
    simp [norm_smul,y,hu]
  have he := h p hp _ hn
  rw [size_smul,energy_smul,Pi.smul_apply,norm_smul,mul_pow] at he
  have hy : 0 < ‖y‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (by simp [y,hu]))
  exact le_of_mul_le_mul_left (by linarith only [he]) hy


end Corner.Strip
