module
public import Resonant.Rungs.Relative

@[expose] public noncomputable section
namespace Corner.Rungs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}


def family (S : Scale) (M : Cylinder) (h t : ℝ) (m : ℕ) : Op S :=
  plus S (central S M h + (t:ℂ) • patch S M h) ((h*m)^2)

lemma endpoint (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ) :
    family S M h 1 m = operator S M h m := by
  simp only [family,operator,Complex.ofReal_one,one_smul]

lemma zero (S : Scale) (M : Cylinder) (h : ℝ) :
    family S M h 0 0 = central S M h := by
  have hz (A : Op S) : (0:ℂ) • A = 0 := by
    ext u
    rw [smul_apply,zero_smul,zero_apply]
  simp [family,plus,hz]

lemma along (u : graph S.A) (M : Cylinder) (h t : ℝ) (m : ℕ) :
    energy (family S M h t m) u = energy (central S M h) u +
      t * energy (patch S M h) u + (h*m)^2 * Rayleigh.mass u := by
  rw [energy,family,plus_self,add_apply,inner_add_right,smul_apply,inner_scale_right,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

lemma Relative.along (hr : Relative S M h δ) (ht : t ∈ Icc (0:ℝ) 1) (u : graph S.A) :
    |t * energy (patch S M h) u| ≤ δ * weight M h u := by
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hr.diag u)

lemma Relative.upper (hr : Relative S M h δ) (ht : t ∈ Icc (0:ℝ) 1)
    (G : Ground v S γ) (ho : Rayleigh.Ordered (family S M h t m) (modeIndex n σ - 1) a) :
    a ≤ bulk v M h n + (h*m)^2 + δ * (bulk v M h n + S.d) := by
  obtain ⟨u,hu,ha,hb⟩ := G.upper ho M h
  rw [Rungs.along] at ha
  have he := (le_abs_self _).trans (hr.along ht u)
  rw [weight] at he
  apply le_of_mul_le_mul_right _ (mass_pos hu)
  linarith only [ha,hb,he,mul_le_mul_of_nonneg_left hb hr.1]

lemma Relative.lower (hr : Relative S M h δ) (ht : t ∈ Icc (0:ℝ) 1)
    (hd : δ ≤ 1) (G : Ground v S γ)
    (ho : Rayleigh.Ordered (family S M h t m) (modeIndex n σ - 1) a) :
    min γ (bulk v M h n) + (h*m)^2 - δ * (min γ (bulk v M h n) + S.d) ≤ a := by
  obtain ⟨u,hu,hb,ha⟩ := G.lower ho M h
  rw [Rungs.along] at ha
  have he := (abs_le.mp (hr.along ht u)).1
  rw [weight] at he
  apply le_of_mul_le_mul_right _ (mass_pos hu)
  linarith only [ha,he,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hd)]


end Corner.Rungs
