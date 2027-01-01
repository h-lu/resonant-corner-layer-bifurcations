module
public import Resonant.Variation.Growth

/-! The tail filter is uniform in the family, direction coordinate,
time in the indicated window, and angle on the contour. -/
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

structure Index (ι : Type) where
  i : ℕ
  j : ι
  a : ℝ
  t : ℝ
  θ : ℝ

def tail (ι : Type) (S : ℕ → Set ℝ) : Filter (Index ι) where
  sets := {s | ∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t ∈ S i, ∀ θ ∈ angles,
    (⟨i,j,a,t,θ⟩ : Index ι) ∈ s}
  univ_sets := Eventually.of_forall fun _ _ _ _ _ _ _ _ => trivial
  sets_of_superset := fun h hs => h.mono fun _ hi j a ha t ht θ hθ => hs (hi j a ha t ht θ hθ)
  inter_sets := fun hx hy => (hx.and hy).mono fun _ hi j a ha t ht θ hθ =>
    ⟨hi.1 j a ha t ht θ hθ,hi.2 j a ha t ht θ hθ⟩

def size (H : ℕ → ℝ) (x : Index ι) := H x.i

lemma tail_iff {P : Index ι → Prop} :
    (∀ᶠ x in tail ι S, P x) ↔
      ∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t ∈ S i, ∀ θ ∈ angles, P ⟨i,j,a,t,θ⟩ := Iff.rfl

lemma eventually_small (hH : Down H) : ∀ᶠ i in atTop, H i ≤ 1 :=
  hH.2.2.eventually (ge_mem_nhds zero_lt_one)

lemma tail_scale (hH : Down H) : Scale (tail ι S) (size H) := by
  apply tail_iff.mpr
  filter_upwards [eventually_small hH] with i hi j _ _ _ _ _ _
  exact ⟨hH.1 i,hi⟩

def along (f : Index ι → ℂ) (x : Index ι) (a : ℝ) := f { x with a }

def Polynomial (H : ℕ → ℝ) (S : ℕ → Set ℝ) (f : Index ι → ℂ) :=
  ∃ A, Growth (tail ι S) (size H) A ∧
    ∀ᶠ x in tail ι S, VariationBound (along f x) x.a (A x)

abbrev family (H : ℕ → ℝ) (S : ℕ → Set ℝ) (u : Index ι → ℝ → ℂ) :=
  Tower (tail ι S) (Polynomial H S) Index.t u

variable {f₁ f₂ : Index ι → ℂ} {u : Index ι → ℝ → ℂ}

lemma poly_rules (hH : Down H) : Rules (tail ι S) (Polynomial H S) := by
  have hd := tail_scale (ι := ι) (S := S) hH
  constructor
  · intro f g hf he
    obtain ⟨A,hA,h⟩ := hf
    refine ⟨A,hA,tail_iff.mpr ?_⟩
    filter_upwards [tail_iff.mp h,tail_iff.mp he] with i hi he' j a ha t ht θ hθ
    apply (hi j a ha t ht θ hθ).congr
    filter_upwards [(continuous_abs.continuousAt (x := a)).eventually (gt_mem_nhds ha)] with u hu
    exact he' j u hu t ht θ hθ
  · intro c
    exact ⟨_,Growth.const (norm_nonneg c),
      Eventually.of_forall fun _ => VariationBound.const le_rfl⟩
  · rintro f g ⟨A,hA,h⟩ ⟨B,hB,g'⟩
    exact ⟨_,hA.add hB hd,(h.and g').mono fun _ hx => hx.1.add hx.2⟩
  · rintro f g ⟨A,hA,h⟩ ⟨B,hB,g'⟩
    have h' := hA.mul hB hd
    exact ⟨_,h'.add h' hd,(h.and g').mono fun _ hx => hx.1.mul hx.2⟩

lemma Polynomial.finish (h : Polynomial H S f₁) (hH : Down H) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t ∈ S i, ∀ θ ∈ angles,
      VariationBound (fun u => f₁ ⟨i,j,u,t,θ⟩) a (C*(H i)^(-C)) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨C,hC,hc⟩ := hA.finish (tail_scale hH)
  exact ⟨C,hC,tail_iff.mp ((h.and hc).mono fun _ hx => hx.1.mono hx.2)⟩

lemma Polynomial.of_estimate (hH : Down H) (hC : 0 < C)
    (h : ∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t ∈ S i, ∀ θ ∈ angles,
      VariationBound (fun u => f₁ ⟨i,j,u,t,θ⟩) a (C*(H i)^b)) : Polynomial H S f₁ :=
  ⟨_,Growth.power (tail_scale hH) hC b,tail_iff.mpr h⟩

lemma Polynomial.inv (h : Polynomial H S f₁) (hH : Down H)
    (hne : ∀ᶠ x in tail ι S, f₁ x ≠ 0) {A : Index ι → ℝ} (ha : Growth (tail ι S) (size H) A)
    (hb : ∀ᶠ x in tail ι S, ‖(f₁ x)⁻¹‖ ≤ A x) : Polynomial H S (fun x => (f₁ x)⁻¹) := by
  obtain ⟨B,hB,h⟩ := h
  have hd := tail_scale (ι := ι) (S := S) hH
  refine ⟨_,ha.add (hB.mul (ha.mul ha hd) hd) hd,?_⟩
  filter_upwards [h,hne,hb] with x hx hn hy
  exact hx.inv hn hy

lemma family_inverse (h : family H S u) (hH : Down H)
    (hne : ∀ᶠ x in tail ι S, u x x.t ≠ 0) {A : Index ι → ℝ} (ha : Growth (tail ι S) (size H) A)
    (hb : ∀ᶠ x in tail ι S, ‖(u x x.t)⁻¹‖ ≤ A x) : family H S (fun x t => (u x t)⁻¹) :=
  Tower.inv h (poly_rules hH) hne ((Tower.base h).inv hH hne ha hb)

end Corner.Variation
