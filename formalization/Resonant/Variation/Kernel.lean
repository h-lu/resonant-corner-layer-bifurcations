module
public import Resonant.Variation.Uniform

/-! Polynomial variation estimates for all the time derivatives of
the moving contour formula. No choice of a branch at the two roots occurs. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
variable {I : Set ℝ} {m : Line}
variable {ι : Type} {H : ℕ → ℝ} {S : ℕ → Set ℝ} {p b P₀ : ℝ}
    {μ : ℕ → ι → VarLevel} {M : ℕ → ι → VarMinimum}

def radius (H : ℕ → ℝ) (b : ℝ) (i : ℕ) := (H i)^b/2
def node (H : ℕ → ℝ) (b : ℝ) (x : Index ι) := point (radius H b x.i) x.θ

lemma radius_pos (hH : Down H) (b : ℝ) (i : ℕ) : 0 < radius H b i :=
  half_pos (Real.rpow_pos_of_pos (hH.1 _) _)

lemma node_norm (hH : Down H) (b : ℝ) (x : Index ι) : ‖node H b x‖ = radius H b x.i :=
  point_norm (radius_pos hH b _) _

lemma node_poly (hH : Down H) (b : ℝ) : Polynomial H S (node (ι := ι) H b) := by
  refine ⟨_,Growth.power (tail_scale hH) (by norm_num : (0:ℝ)<1/2) b,?_⟩
  exact Eventually.of_forall fun x => VariationBound.const (c := node H b x)
    (by rw [node_norm hH]; unfold radius size; exact le_of_eq (by ring))

def atNode (H : ℕ → ℝ) (b : ℝ) (μ : ℕ → ι → VarLevel) (x : Index ι) (u : ℝ) :=
  μ x.i x.j x.a u (node H b x)
def minimumC (M : ℕ → ι → VarMinimum) (x : Index ι) (u : ℝ) :=
  Complex.ofReal (M x.i x.j x.a u)
def denom (H : ℕ → ℝ) (b : ℝ) (M : ℕ → ι → VarMinimum) (x : Index ι) (u : ℝ) :=
  node H b x ^ 2 + minimumC M x u
def integrands (H : ℕ → ℝ) (b : ℝ) (μ : ℕ → ι → VarLevel) (M : ℕ → ι → VarMinimum)
    (x : Index ι) := integrand (μ x.i x.j x.a) (M x.i x.j x.a) (radius H b x.i) x.θ
def factors (μ : ℕ → ι → VarLevel) (M : ℕ → ι → VarMinimum) (x : Index ι) :=
  factor (μ x.i x.j x.a) (M x.i x.j x.a)

structure Setup (H : ℕ → ℝ) (p b : ℝ) (μ : ℕ → ι → VarLevel) (M : ℕ → ι → VarMinimum)
    (S : ℕ → Set ℝ) : Prop where
  down : Down H
  data : AnalyticBounds H p b μ M
  sub : ∀ᶠ i in atTop, ∀ t ∈ S i, |t| ≤ (H i)^p
  window : ∀ᶠ i in atTop, ∀ j a, |a| < 1 →
    Window (μ i j a) (M i j a) (S i) (radius H b i) ((H i)^b)

namespace Setup
variable (p₁ : Setup H p b μ M S)
include p₁

lemma zmem (x : Index ι) : ‖node H b x‖ < (H x.i)^b := by
  rw [node_norm p₁.down]
  exact half_lt_self (Real.rpow_pos_of_pos (p₁.down.1 _) _)

lemma points : family H S (atNode H b μ) := by
  constructor
  · apply tail_iff.mpr
    filter_upwards [p₁.window] with i hi j a ha t ht θ _
    exact (((hi j a ha).disk t ht).2.2 _ (p₁.zmem ⟨i,j,a,t,θ⟩)).2.1
  intro k
  obtain ⟨C,hC,h⟩ := p₁.data.2.1 k
  refine Polynomial.of_estimate (b := -C) p₁.down hC ?_
  filter_upwards [p₁.sub,h] with i hs hi j a ha t ht θ _
  exact (hi j a ha t (hs _ ht)).2 _ (p₁.zmem ⟨i,j,a,t,θ⟩)

lemma minima : family H S (minimumC M) := by
  constructor
  · apply tail_iff.mpr
    filter_upwards [p₁.window] with i hi j a ha t ht _ _
    exact cast_smooth ((hi j a ha).disk t ht).1
  intro k
  obtain ⟨C,hC,h⟩ := p₁.data.2.1 k
  refine Polynomial.of_estimate (b := -C) p₁.down hC ?_
  filter_upwards [p₁.window,p₁.sub,h] with i hw hs hi j a ha t ht θ _
  apply (hi j a ha t (hs _ ht)).1.congr
  filter_upwards [(continuous_abs.continuousAt (x := a)).eventually (gt_mem_nhds ha)] with u hu
  have w := hw j u hu
  exact (cast_iter w.op (fun v hv => (w.disk v hv).1) k ht).symm

lemma inverse : family H S (fun x u => (denom H b M x u)⁻¹) := by
  have a := poly_rules (ι := ι) (S := S) p₁.down
  have hp := node_poly (ι := ι) (S := S) p₁.down b
  have hsq : Polynomial H S (fun x : Index ι => node H b x ^ 2) := by
    simpa only [sq] using a.mul hp hp
  have h : family H S (denom H b M) := (Tower.const hsq a).add p₁.minima a
  refine family_inverse h p₁.down (tail_iff.mpr ?_)
    (Growth.power (tail_scale p₁.down) (by norm_num : (0:ℝ) < 8) (-(b*2))) (tail_iff.mpr ?_)
  · filter_upwards [p₁.window] with i hs j a ha t ht θ _
    exact den_lower_ne (radius_pos p₁.down b i) ((hs j a ha).small t ht) θ
  · filter_upwards [p₁.window] with i hs j a ha t ht θ _
    have hr := radius_pos p₁.down b i
    rw [norm_inv]
    refine (inv_anti₀ (by positivity : (0:ℝ) < radius H b i ^ 2 / 2)
      (den_lower hr ((hs j a ha).small t ht) θ)).trans_eq ?_
    change (((H i)^b / 2)^2/2)⁻¹ = 8 * (H i)^(-(b*2))
    rw [Real.rpow_neg (p₁.down.1 _).le,
      show (H i)^(b*2) = ((H i)^b)^2 by
        simpa using Real.rpow_mul_natCast (p₁.down.1 i).le b 2]
    ring

lemma kernels : family H S (integrands H b μ M) := by
  have a := poly_rules (ι := ι) (S := S) p₁.down
  exact (Tower.const (a.const (4*π:ℂ)⁻¹) a).mul
    (((Tower.const (node_poly p₁.down b) a).mul p₁.inverse a).mul p₁.points a) a

lemma factors_poly : family H S (factors μ M) := by
  constructor
  · apply tail_iff.mpr
    filter_upwards [p₁.window] with i hi j a ha t ht _ _
    exact (hi j a ha).smooth ht
  intro k
  obtain ⟨C,hC,hb⟩ := Polynomial.finish (p₁.kernels.level k) p₁.down
  refine Polynomial.of_estimate (b := -C) p₁.down (show 0 < C*(2*π) by positivity) ?_
  filter_upwards [p₁.window,hb] with i hw hi j a ha t ht θ _
  have hI : IsOpen {u : ℝ | |u| < 1} := isOpen_lt continuous_abs continuous_const
  let G := fun θ u => iteratedDeriv k (integrand (μ i j u) (M i j u) (radius H b i) θ) t
  have hv := var_integral (G := G) (C := C*(H i)^(-C)) hI (show |a| < 1 from ha)
    (fun u hu => jet_cont (hw j u hu).reg k ht)
    (fun u hu θ hθ => hi j u hu t ht θ hθ)
  refine (hv.mono (D := C*(2*π)*(H i)^(-C)) (le_of_eq (by ring))).congr ?_
  filter_upwards [hI.mem_nhds (show a ∈ _ from ha)] with u hu
  exact ((hw j u hu).iter k ht).symm

end Setup
end Corner.Variation
