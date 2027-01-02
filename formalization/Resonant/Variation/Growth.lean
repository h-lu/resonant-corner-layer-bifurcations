module
public import Resonant.Variation.Integral

/-! Closure of estimates with an unspecified loss of a finite power.
The auxiliary majorants are pointwise functions. They are converted to
the single constant C and exponent -C only at the output. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
variable {I : Set ℝ} {m : Line}
variable {X : Type} {L : Filter X} {δ A B : X → ℝ}

def Growth (L : Filter X) (δ A : X → ℝ) :=
  ∃ c > (0:ℝ), ∃ b : ℝ, ∀ᶠ x in L, 0 ≤ A x ∧ A x ≤ c * (δ x)^b

def Scale (L : Filter X) (δ : X → ℝ) := ∀ᶠ x in L, 0 < δ x ∧ δ x ≤ 1

namespace Growth

lemma const {a : ℝ} (ha : 0 ≤ a) : Growth L δ (fun _ => a) := by
  exact ⟨a+1,by positivity,0,Eventually.of_forall fun _ => ⟨ha,by simp⟩⟩

lemma power (hδ : Scale L δ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Growth L δ (fun x => a*(δ x)^b) := by
  refine ⟨a,ha,b,?_⟩
  filter_upwards [hδ] with x hx
  exact ⟨mul_nonneg ha.le (Real.rpow_nonneg hx.1.le _),le_rfl⟩

lemma add (hA : Growth L δ A) (hB : Growth L δ B) (hδ : Scale L δ) :
    Growth L δ (fun x => A x + B x) := by
  obtain ⟨c,hc,b,h⟩ := hA
  obtain ⟨d,hd,e,g⟩ := hB
  refine ⟨c+d,add_pos hc hd,min b e,?_⟩
  filter_upwards [h,g,hδ] with x hx hy hz
  refine ⟨add_nonneg hx.1 hy.1,?_⟩
  rw [add_mul]
  exact add_le_add (hx.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 (min_le_left ..)) hc.le))
    (hy.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 (min_le_right ..)) hd.le))

lemma mul (hA : Growth L δ A) (hB : Growth L δ B) (hδ : Scale L δ) :
    Growth L δ (fun x => A x * B x) := by
  obtain ⟨c,hc,b,h⟩ := hA
  obtain ⟨d,hd,e,g⟩ := hB
  refine ⟨c*d,mul_pos hc hd,b+e,?_⟩
  filter_upwards [h,g,hδ] with x hx hy hz
  refine ⟨mul_nonneg hx.1 hy.1,?_⟩
  rw [Real.rpow_add hz.1,mul_mul_mul_comm]
  exact mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)

lemma finish (hA : Growth L δ A) (hδ : Scale L δ) :
    ∃ C > (0:ℝ), ∀ᶠ x in L, A x ≤ C * (δ x)^(-C) := by
  obtain ⟨c,hc,b,h⟩ := hA
  refine ⟨max c (-b),lt_max_of_lt_left hc,?_⟩
  filter_upwards [h,hδ] with x hx hz
  exact hx.2.trans (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_ge
    hz.1 hz.2 (neg_le.mp (le_max_right ..))) (Real.rpow_nonneg hz.1.le _)
    (hc.le.trans (le_max_left ..)))

end Growth

variable {u v : ℝ → ℂ} {D : ℝ}

lemma _root_.Corner.VariationBound.mono (h : VariationBound u a C) (hc : C ≤ D) :
    VariationBound u a D := ⟨h.1,h.2.1.trans hc,h.2.2.trans hc⟩

lemma _root_.Corner.VariationBound.congr (h : VariationBound u a C) (he : u =ᶠ[𝓝 a] v) :
    VariationBound v a C :=
  ⟨h.1.congr_of_eventuallyEq he.symm,by rw [← he.eq_of_nhds]; exact h.2.1,
    by rw [← he.deriv_eq]; exact h.2.2⟩

lemma _root_.Corner.VariationBound.const {c : ℂ} (h : ‖c‖ ≤ C) :
    VariationBound (fun _ => c) a C :=
  ⟨differentiableAt_const _,h,by simpa using (norm_nonneg _).trans h⟩

lemma _root_.Corner.VariationBound.add (h : VariationBound u a C) (g : VariationBound v a D) :
    VariationBound (fun t => u t + v t) a (C+D) := by
  refine ⟨h.1.fun_add g.1,(norm_add_le ..).trans (add_le_add h.2.1 g.2.1),?_⟩
  rw [(h.1.hasDerivAt.fun_add g.1.hasDerivAt).deriv]
  exact (norm_add_le ..).trans (add_le_add h.2.2 g.2.2)

lemma _root_.Corner.VariationBound.mul (h : VariationBound u a C) (g : VariationBound v a D) :
    VariationBound (fun t => u t * v t) a (C*D+C*D) := by
  have hc := (norm_nonneg _).trans h.2.1
  have hd := (norm_nonneg _).trans g.2.1
  have hm {x y : ℂ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) : ‖x*y‖ ≤ C*D := by
    rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) hc
  refine ⟨h.1.fun_mul g.1,(hm h.2.1 g.2.1).trans (le_add_of_nonneg_right (mul_nonneg hc hd)),?_⟩
  rw [(h.1.hasDerivAt.fun_mul g.1.hasDerivAt).deriv]
  exact (norm_add_le ..).trans (add_le_add (hm h.2.2 g.2.1) (hm h.2.1 g.2.2))

lemma _root_.Corner.VariationBound.inv (h : VariationBound u a C) (hne : u a ≠ 0)
    (hb : ‖(u a)⁻¹‖ ≤ D) :
    VariationBound (fun t => (u t)⁻¹) a (D+C*(D*D)) := by
  have hc := (norm_nonneg _).trans h.2.1
  have hd := (norm_nonneg _).trans hb
  have hh := h.1.hasDerivAt.fun_inv hne
  refine ⟨hh.differentiableAt,hb.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [hh.deriv,div_eq_mul_inv,← inv_pow,sq,norm_mul,norm_neg,norm_mul]
  exact (mul_le_mul h.2.2 (mul_le_mul hb hb (norm_nonneg _) hd) (by positivity) hc).trans
    (le_add_of_nonneg_left hd)

end Corner.Variation
