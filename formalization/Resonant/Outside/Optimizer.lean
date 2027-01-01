module
public import Resonant.Outside.Cube

/-! Sharp cubic inequality with equality and critical scaling. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}

namespace Energy
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (e : Energy X) {g : X → ℝ} {x : X}

lemma scaled (a : ℝ) (y : X) : e.Q (a • y) (a • y) = a^2 * e.Q y y := by
  simp only [map_smul,smul_apply,smul_eq_mul]; ring

lemma normalized (hy : x ≠ 0) : (Real.sqrt (e.Q x x))⁻¹ • x ∈ e.unit := by
  change e.Q _ _ ≤ 1
  rw [e.scaled,inv_pow,Real.sq_sqrt (e.nonneg _),inv_mul_cancel₀ (e.pos hy).ne']

lemma optimize (hg : ∀ a y, g (a • y) = a^3 * g y)
    (hx : x ∈ e.unit) (hmax : ∀ y ∈ e.unit, g y ≤ g x)
    (hy : ∃ y, 0 < g y) :
    ∃ z, 0 < g z ∧ e.Q z z = g z ∧ ∀ w, g z * g w ^ 2 ≤ e.Q w w ^ 3 := by
  have h0 : g 0 = 0 := by simpa using hg 0 0
  have hp : 0 < g x := by
    obtain ⟨y,hy⟩ := hy
    have hn : y ≠ 0 := fun he => by rw [he,h0] at hy; exact lt_irrefl _ hy
    refine lt_of_lt_of_le ?_ (hmax _ (e.normalized hn))
    rw [hg]
    exact mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (e.pos hn))) _) hy
  have bound (w : X) : g w ^ 2 ≤ (g x)^2 * (e.Q w w)^3 := by
    by_cases hn : w = 0
    · simp [hn,h0]
    let r := Real.sqrt (e.Q w w)
    have hr : 0 < r := Real.sqrt_pos.mpr (e.pos hn)
    have he := Real.sq_sqrt (e.nonneg w)
    have hpos : r⁻¹ • w ∈ e.unit := e.normalized hn
    have hneg : (-r⁻¹) • w ∈ e.unit := by
      change e.Q _ _ ≤ 1
      rw [e.scaled,neg_sq,← e.scaled]; exact hpos
    have hup := hmax _ hpos
    have hlo := hmax _ hneg
    rw [hg,inv_pow,← div_eq_inv_mul,div_le_iff₀ (by positivity)] at hup
    rw [hg,neg_pow,inv_pow] at hlo
    norm_num at hlo
    have hlo' : -(g w) ≤ g x * r^3 := by
      apply (div_le_iff₀ (by positivity)).mp
      ring_nf at hlo ⊢
      exact hlo
    have hb := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨neg_le.mp hlo',hup⟩) 2
    rw [sq_abs,mul_pow,← pow_mul,show 3*2 = 2*3 by rfl,pow_mul,show r^2 = _ from he] at hb
    exact hb
  have he : e.Q x x = 1 := by
    refine le_antisymm hx (le_of_pow_le_pow_left₀ (n := 3) (by decide) (e.nonneg _) ?_)
    rw [one_pow]
    exact le_of_mul_le_mul_left (by simpa using bound x) (sq_pos_of_pos hp)
  refine ⟨(g x)⁻¹ • x,?_,?_,?_⟩
  · rw [hg]; positivity
  · rw [e.scaled,hg,he]; field_simp
  · intro w
    rw [hg,show (g x)⁻¹^3 * g x = ((g x)^2)⁻¹ by field_simp]
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hp)).mpr (bound w)

end Energy

def objective (z : Space hd) := cube d (J hd z)

structure Maximizer (e : Energy (Space hd)) (z : Space hd) : Prop where
  pos : 0 < objective z
  energy : e.Q z z = objective z
  sharp : ∀ w, objective z * objective w ^ 2 ≤ e.Q w w ^ 3

lemma maximizing (T : Embedding hd) (e : Energy (Space hd)) (h : ∃ y : Space hd, 0 < objective y) :
    ∃ z, Maximizer e z := by
  obtain ⟨x,hx,hm⟩ := e.maximum T.compact (continuous_signed d)
  have he (y : Space hd) : signed (T.L y) = objective y := T.eq y
  have hg (a : ℝ) (z : Space hd) : objective (a • z) = a^3 * objective z := by
    rw [← he,← he,T.smul]
  obtain ⟨z,hz,hq,hs⟩ := e.optimize hg hx (fun y hy => by rw [← he,← he]; exact hm _ hy) h
  exact ⟨z,hz,hq,hs⟩

end Corner.Outside
