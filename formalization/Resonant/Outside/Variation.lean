module
public import Resonant.Outside.Optimizer

/-! First and constrained second variation. A polynomial nonnegative
for both signs of the increment has zero linear term. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}

lemma linear_term {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ t, 0 ≤ t * g t) : g 0 = 0 := by
  refine le_antisymm (le_of_tendsto (hg.continuousWithinAt (s := Iio 0) (x := 0)) ?_)
    (ge_of_tendsto (hg.continuousWithinAt (s := Ioi 0) (x := 0)) ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact nonpos_of_mul_nonneg_right (h t) ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact nonneg_of_mul_nonneg_right (h t) ht

lemma quadratic_term {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ t, 0 ≤ t^2 * g t) : 0 ≤ g 0 := by
  refine ge_of_tendsto (hg.continuousWithinAt (s := Ioi 0) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact nonneg_of_mul_nonneg_right (h t) (sq_pos_of_pos ht)

lemma scalar {D a b c r s : ℝ} (hp : 0 < D)
    (h : ∀ t : ℝ, D * (D+3*t*c+3*t^2*r+t^3*s)^2 ≤ (D+2*t*a+t^2*b)^3) :
    a = c ∧ (a = 0 → 2*r ≤ b) := by
  let f t := D+2*t*a+t^2*b
  let g t := D+3*t*c+3*t^2*r+t^3*s
  have hh : ∀ t : ℝ, f t ^3-D*(g t)^2 =
      t*((2*a+t*b)*(f t^2+D*f t+D^2) - D*(3*c+3*t*r+t^2*s)*(g t+D)) := by
    intro t
    have hf : f t-D = t*(2*a+t*b) := by unfold f; ring
    have hg : g t-D = t*(3*c+3*t*r+t^2*s) := by unfold g; ring
    calc
      _ = (f t-D)*(f t^2+D*f t+D^2) - D*(g t-D)*(g t+D) := by ring
      _ = _ := by rw [hf,hg]; ring
  have h1 := linear_term (g := fun t => (2*a+t*b)*(f t^2+D*f t+D^2) -
    D*(3*c+3*t*r+t^2*s)*(g t+D)) (by unfold f g; fun_prop)
    (fun t => by rw [← hh]; exact sub_nonneg.mpr (h _))
  simp only [f,g,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0),add_zero] at h1
  have he : a = c := by
    apply mul_left_cancel₀ (sq_pos_of_pos hp).ne'
    linarith
  refine ⟨he,fun ha => ?_⟩
  have hc : c = 0 := he ▸ ha
  have h2 := quadratic_term (g := fun t => b*(f t^2+D*f t+D^2) -
    D*(3*r+t*s)*(g t+D)) (by unfold f g; fun_prop)
    (fun t => by
      have hu : 0 ≤ f t ^3-D*(g t)^2 := sub_nonneg.mpr (h _)
      rw [hh,ha,hc] at hu
      exact hu.trans_eq (by ring))
  simp [f,g] at h2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith

def mixed (z w : Space hd) := ∫ x in d.Ω, (J hd z x)^2 * (J hd w x)

lemma integrable_mixed (T : Embedding hd) (z w : Space hd) :
    Integrable (fun x => (J hd z x)^2 * (J hd w x)) (volume.restrict d.Ω) :=
  int_quadratic (T.mem _) (T.mem _)

set_option maxHeartbeats 750000 in
lemma objective_step (T : Embedding hd) (z w : Space hd) (t : ℝ) :
    objective (z + t • w) = objective z + 3*t*mixed z w + 3*t^2*mixed w z + t^3*objective w := by
  have h₀ := int_cube (T.mem z)
  have h₁ := (integrable_mixed T z w).const_mul (3*t)
  have h₂ := (integrable_mixed T w z).const_mul (3*t^2)
  have h₃ := (int_cube (T.mem w)).const_mul (t^3)
  unfold objective mixed cube
  erw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add h₀ h₁,
    ← integral_add (h₀.add h₁) h₂,← integral_add ((h₀.add h₁).add h₂) h₃,map_add,map_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (J hd z) (t • J hd w),Lp.coeFn_smul t (J hd w)] with x hx hy
  rw [hx,Pi.add_apply,hy,Pi.smul_apply,smul_eq_mul]
  simp only [Pi.add_apply]
  ring

variable {e : Energy (Space hd)}
set_option maxHeartbeats 650000 in
lemma Maximizer.pair (hz : Maximizer e z) (T : Embedding hd) (w : Space hd) :
    e.Q z w = mixed z w ∧ (e.Q z w = 0 → 2*mixed w z ≤ e.Q w w) := by
  refine scalar (s := objective w) hz.pos fun t => ?_
  have h := hz.sharp (z+t • w)
  have he : e.Q (z+t • w) (z+t • w) = objective z + 2*t*e.Q z w+t^2*e.Q w w := by
    simp only [map_add,map_smul,smul_apply,add_apply,smul_eq_mul,hz.energy,e.sym w z]
    ring
  rwa [he,objective_step T] at h

end Corner.Outside
